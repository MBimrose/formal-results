#!/usr/bin/env python3
"""Create results/<slug>/ for one single-file proof and run the local checks.

    tools/package_result.py --id <problem id> --file <our file.lean> [--slug <slug>]
        [--fc-root DIR] [--statements DIR] [--catalog FILE] [--template-project DIR]
        [--build] [--comparator] [--force]

What it does
  1. Finds the target statement:
     * a formal-conjectures id (in the site catalog with a `file`): the declaration and the
       file's other definitions are copied from the formal-conjectures checkout;
       `@[category ...]`/`@[AMS ...]` attributes are removed and FormalConjecturesUtil is
       replaced by Mathlib; every other theorem/lemma of that file is dropped;
     * otherwise the site's own statement file `<statements>/<id>.lean` (already Mathlib-only).
  2. Writes Challenge.lean (module header, `@[expose] public section`, statement with `sorry`).
     If our file is a refutation (`OMA.disproof : ¬ type_of% @X`), the Challenge states the
     negation as `theorem X.disproof : ¬ (∀ ..., T)` (the policy needs the advertised claim as
     the compared theorem).
  3. Writes Solution.lean: the same statement definitions, then our proof (imports and
     personal credit lines removed, `type_of% @X` replaced by a private abbreviation of the
     statement), then the compared theorem under its Challenge name, proved from OMA.solution or
     OMA.disproof. The `X.answer = OMA.answer → ...` form (a definition left open in the
     statement) is NOT handled automatically: the Solution gets a TODO and must be finished by
     hand as in results/erdos-409-part-i.
  4. Copies lean-toolchain / lake-manifest.json from a reference project (default
     results/erdos-409-part-i) so that all results share one Mathlib revision; writes
     lakefile.toml, comparator.json, a formalization.yaml template and a README template, and
     points .lake/packages at a shared package directory to avoid one Mathlib copy per result.
  5. Runs tools/check_sources.py on the project; with --build also `lake build` and an axiom
     check (#print axioms of each compared theorem); with --comparator also
     tools/verify_comparator.sh.

The generated Challenge must be read by a person: the statement of record is the one thing that
cannot be mechanical. The generated formalization.yaml and README contain TODO markers that
tools/validate_metadata.py and a human reviewer must clear.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_FC = Path(os.environ.get("RESULTS_FC_ROOT", "formal-conjectures"))
DEFAULT_STATEMENTS = Path(os.environ.get("RESULTS_STATEMENTS", "open-math-agents/statements"))
DEFAULT_CATALOG = Path(os.environ.get("RESULTS_CATALOG", "open-math-agents/data/catalog.json"))
SHARED_PACKAGES = ROOT / ".lake-shared" / "packages"

CMD_START = re.compile(
    r"^(/--|/-!|/-|@\[|theorem\b|lemma\b|def\b|abbrev\b|noncomputable\b|private\b|protected\b|"
    r"instance\b|structure\b|class\b|inductive\b|namespace\b|end\b|open\b|variable\b|section\b|"
    r"universe\b|set_option\b|scoped\b|local\b|notation\b|infix|infixl|infixr|prefix|postfix|"
    r"macro\b|syntax\b|attribute\b|--|public\b|module\b|import\b|example\b|#)")


def log(msg):
    print(f"[package] {msg}", flush=True)


def split_commands(text):
    """Split Lean source into top-level chunks starting at column-0 command keywords.

    A docstring or attribute line is glued to the declaration that follows it."""
    lines = text.splitlines(keepends=True)
    chunks, cur, in_comment = [], [], 0
    for line in lines:
        starts = in_comment == 0 and line[:1] not in (" ", "\t", "\n", "") and CMD_START.match(line)
        if starts and cur and not _is_prefix_only(cur):
            chunks.append("".join(cur))
            cur = []
        cur.append(line)
        in_comment += line.count("/-") - line.count("-/")
        in_comment = max(in_comment, 0)
    if cur:
        chunks.append("".join(cur))
    return chunks


def _is_prefix_only(cur):
    """True if the pending chunk is only docstrings/attributes waiting for their declaration."""
    body = "".join(cur).strip()
    if not body:
        return False
    if body.startswith("/--") and body.endswith("-/"):
        return True
    if re.fullmatch(r"(@\[[^\]]*\]\s*)+", body):
        return True
    if body.startswith("/--") and re.search(r"-/\s*(@\[[^\]]*\]\s*)+$", body):
        return True
    return False


def decl_name(chunk):
    m = re.search(r"^(?:(?:private|protected|noncomputable|public)\s+)*"
                  r"(theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+([^\s:(\[{]+)",
                  _strip_prefix(chunk), re.M)
    return (m.group(1), m.group(2)) if m else (None, None)


def _strip_prefix(chunk):
    s = re.sub(r"^/--.*?-/\s*", "", chunk, flags=re.S)
    s = re.sub(r"^(@\[[^\]]*\]\s*)+", "", s)
    return s


def clean_fc(chunk):
    chunk = re.sub(r"@\[category[^\]]*\]\s*\n?", "", chunk)
    chunk = re.sub(r"@\[AMS[^\]]*\]\s*\n?", "", chunk)
    return chunk


def split_statement(chunk):
    """For `theorem NAME binders : TYPE := proof`, return (header_until_name, name, binders, type)."""
    body = _strip_prefix(chunk)
    m = re.match(r"(theorem|lemma)\s+(\S+)", body)
    if not m:
        raise ValueError("not a theorem")
    rest = body[m.end():]
    # Find the colon at bracket depth 0 that separates binders from the type.
    depth, colon = 0, None
    for i, ch in enumerate(rest):
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth -= 1
        elif ch == ":" and depth == 0 and rest[i:i + 2] != ":=":
            colon = i
            break
    assign = rest.rfind(":=")
    binders, typ = rest[:colon].strip(), rest[colon + 1:assign].strip()
    return m.group(2), binders, typ


def binders_to_pi(binders, typ):
    if not binders:
        return typ
    return f"∀ {binders}, {typ}"


def load_catalog(path):
    data = json.loads(Path(path).read_text())
    return {p["id"]: p for p in data["problems"]}


def statement_source(args, cat):
    """Return (kind, chunks, namespace_opens, target_short_name, full_name, provenance)."""
    entry = cat.get(args.id)
    if entry and entry.get("file"):
        path = Path(args.fc_root) / entry["file"]
        text = path.read_text()
        commit = subprocess.run(["git", "-C", str(args.fc_root), "rev-parse", "HEAD"],
                                capture_output=True, text=True).stdout.strip()
        prov = f"google-deepmind/formal-conjectures {entry['file']} at {commit}"
        return "fc", text, entry["decl"], prov
    path = Path(args.statements) / f"{args.id}.lean"
    if not path.is_file():
        sys.exit(f"no statement found for {args.id} (catalog file or {path})")
    return "site", path.read_text(), None, f"lefttosolve.com statement statements/{args.id}.lean"


def build_statement(kind, text, decl):
    """Return (prefix_chunks, target_chunk, suffix_chunks, full_name)."""
    chunks = split_commands(text)
    out, target, ns = [], None, []
    full = None
    for ch in chunks:
        s = ch.lstrip()
        if s.startswith(("import ", "module", "public import")):
            continue
        if s.startswith("/-\nCopyright") or s.startswith("/-\n Copyright"):
            continue
        if kind == "fc":
            ch = clean_fc(ch)
        # Personal handles of statement authors are not reproduced (repository text policy);
        # credit for the statement goes in formalization.yaml / README by name if wanted.
        ch = re.sub(r"(?m)^\s*(--\s*)?Credit:\s*@.*\n", "", ch)
        if s.startswith("namespace "):
            ns.append(s.split()[1])
        elif s.startswith("end ") and ns and s.split()[1] == ns[-1]:
            ns.pop()
        k, name = decl_name(ch)
        if k in ("theorem", "lemma"):
            fq = ".".join(ns + [name])
            if (decl and fq == decl) or (not decl and name == "main"):
                target, full = ch, fq
                out.append(("TARGET", ch))
            # other theorems are dropped
            continue
        if re.match(r"@\[expose\] public section|public section", s):
            continue
        out.append(("CHUNK", ch))
    if target is None:
        sys.exit("target theorem not found in statement source")
    return out, full


def proof_form(proof_text, full):
    if re.search(r"theorem\s+OMA\.disproof\s*:\s*¬\s*\(?\s*type_of%\s*@" + re.escape(full), proof_text):
        return "disproof"
    if re.search(r"theorem\s+OMA\.solution\s*:\s*type_of%\s*@" + re.escape(full), proof_text):
        return "proof"
    if re.search(r"theorem\s+OMA\.solution\s*:\s*\S+\.answer\s*=", proof_text):
        return "answer"
    return "unknown"


def clean_proof(text):
    keep = []
    for line in text.splitlines():
        if re.match(r"\s*(public\s+)?import\s", line):
            continue
        if re.match(r"\s*--\s*Credit:\s*@", line):
            continue
        keep.append(line)
    return "\n".join(keep).strip() + "\n"


HEADER = "module\n\npublic import Mathlib\n"


def write_project(args, kind, stmt_items, full, prov, proof_text):
    proj = ROOT / "results" / args.slug
    if proj.exists() and not args.force:
        sys.exit(f"{proj} exists (use --force)")
    proj.mkdir(parents=True, exist_ok=True)
    form = proof_form(proof_text, full)
    log(f"target {full}; statement from {kind}; proof form: {form}")
    short = full.rsplit(".", 1)[-1]

    body_chunks = [c for t, c in stmt_items if t == "CHUNK"]
    target_chunk = next(c for t, c in stmt_items if t == "TARGET")
    _, binders, typ = split_statement(target_chunk)
    pi = binders_to_pi(binders, typ)
    univs = sorted(set(re.findall(r"^universe\s+(.+)$", "".join(c for _, c in stmt_items), re.M)))
    univs = [u for line in univs for u in line.split()]
    uparams = (".{" + ", ".join(univs) + "}") if univs else ""

    # Challenge: statement chunks with the target in place (as is, or negated).
    ch_parts = []
    for t, c in stmt_items:
        if t == "TARGET" and form == "disproof":
            name = _strip_prefix(c).split()[1]
            ch_parts.append(f"/-- The statement `{full}` is false. -/\n"
                            f"theorem {name}.disproof :\n    ¬ ({pi}) := by\n  sorry\n\n")
        else:
            ch_parts.append(c)
    challenge = (HEADER + "\n/-!\n# Statement of record\n\nTODO(review): check this statement "
                 f"against its source ({prov}).\n-/\n\n@[expose] public section\n\n"
                 + "".join(ch_parts).rstrip() + "\n")
    (proj / "Challenge.lean").write_text(challenge)

    compared = f"{full}.disproof" if form == "disproof" else full

    # Solution: statement definitions, private target abbreviation, our proof, compared theorem.
    # Namespaces/opens of the statement are replayed around the final theorem.
    opens = "".join(c for c in body_chunks if c.lstrip().startswith("open "))
    nss = full.split(".")[:-1]
    # Statement chunks up to (not including) the target: definitions only.
    pre = []
    for t, c in stmt_items:
        if t == "TARGET":
            break
        pre.append(c)
    post_ns = "".join(f"end {n}\n" for n in reversed(_open_namespaces(pre)))
    proof = clean_proof(proof_text).replace(f"type_of% @{full}", "OMA.Target")
    if form == "proof":
        final_proof = "by\n  first\n  | exact OMA.solution\n  | (intros; apply OMA.solution <;> assumption)"
    elif form == "disproof":
        final_proof = "OMA.disproof"
    else:
        final_proof = ("by\n  -- TODO(port): supply the open definition(s) and finish by hand\n  sorry")
    if form == "disproof":
        final_decl = f"public theorem {short}.disproof{uparams} :\n    ¬ ({pi}) :=\n  {final_proof}\n"
    else:
        final_decl = f"public theorem {short}{uparams} {binders} :\n    {typ} :=\n  {final_proof}\n"
    solution = (HEADER + "\n/-!\n# Solution\n\nProof of the statement in Challenge.lean. Produced by "
                "tools/package_result.py from our original single-file proof.\n-/\n\n"
                "@[expose] public section\n\n" + "".join(pre).rstrip() + "\n\n" + post_ns
                + "\nend\n\n" + opens
                + "".join(f"namespace {n}\n" for n in nss) + opens
                + f"\n/-- The compared statement, as a proposition. -/\nabbrev _root_.OMA.Target{uparams} : Prop :=\n  {pi}\n\n"
                + "".join(f"end {n}\n" for n in reversed(nss)) + "\n"
                + proof + "\n"
                + "".join(f"namespace {n}\n" for n in nss) + opens + "\n"
                + final_decl + "".join(f"end {n}\n" for n in reversed(nss)))
    (proj / "Solution.lean").write_text(solution)

    ref = Path(args.template_project)
    for f in ("lean-toolchain",):
        shutil.copy(ref / f, proj / f)
    pkg = re.sub(r"[^A-Za-z0-9]", "", args.slug.title())
    manifest = json.loads((ref / "lake-manifest.json").read_text())
    manifest["name"] = pkg
    (proj / "lake-manifest.json").write_text(json.dumps(manifest, indent=1) + "\n")
    mathlib_rev = next(p["inputRev"] for p in manifest["packages"] if p["name"] == "mathlib")
    (proj / "lakefile.toml").write_text(
        f'name = "{pkg}"\nversion = "0.1.0"\ndefaultTargets = ["Challenge", "Solution"]\n\n'
        '[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4.git"\n'
        f'rev = "{mathlib_rev}"\n\n[[lean_lib]]\nname = "Challenge"\nroots = ["Challenge"]\n\n'
        '[[lean_lib]]\nname = "Solution"\nroots = ["Solution"]\n')
    cfg = {"challenge_module": "Challenge", "solution_module": "Solution",
           "theorem_names": [compared], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}
    if form == "answer":
        cfg["definition_names"] = [d for d in re.findall(r"def\s+(\S+\.answer)\b", "".join(pre))]
    (proj / "comparator.json").write_text(json.dumps(cfg, indent=2) + "\n")
    (proj / "formalization.yaml").write_text(YAML_TEMPLATE.format(id=args.id, full=compared, prov=prov))
    (proj / "README.md").write_text(README_TEMPLATE.format(id=args.id, full=compared, prov=prov,
                                                           slug=args.slug))
    # Shared Lake packages (identical manifests): saves one Mathlib checkout + cache per result.
    lake = proj / ".lake"
    lake.mkdir(exist_ok=True)
    if not (lake / "packages").exists():
        ref_pk = ref / ".lake" / "packages"
        target = ref_pk.resolve() if ref_pk.exists() else SHARED_PACKAGES
        (lake / "packages").symlink_to(target, target_is_directory=True)
    return proj, compared


def _open_namespaces(chunks):
    ns = []
    for c in chunks:
        s = c.lstrip()
        if s.startswith("namespace "):
            ns.append(s.split()[1])
        elif s.startswith("end ") and ns and len(s.split()) > 1 and s.split()[1] == ns[-1]:
            ns.pop()
    return ns


YAML_TEMPLATE = """\
# TODO(review): confirm the authorship, licence and automation wording for this result.
# TODO(review): fill every TODO field; run tools/validate_metadata.py on this file.
version: "v0.4"
project:
  name: "TODO: title of the result ({id})"
  description: >-
    TODO: concise public abstract of what {full} states and proves.
  authors:
    - "Miles Bimrose"
  license: "Apache-2.0"
  responsible_maintainers:
    - "Miles Bimrose"
classification:
  arxiv: [TODO]
  msc2020: [TODO]
sources:
  - title: "TODO: source of the problem / result"
    id: "TODO"
    relationship: TODO
related_formalizations:
  - id: "TODO: {prov}"
    relationship: other
    note: "Challenge.lean restates the target statement from this source."
status:
  scope: >-
    TODO: exactly what is and is not proved.
  sorry_count: 0
  sorry_in_definitions: 0
  axioms: []
automation:
  methods:
    - method: autonomous
      models: ["grange-1", "holonyak-2"]
      framework: "in-house autonomous multi-agent Lean proving system"
      tool_setup: >-
        AI-generated: written by an autonomous multi-agent system of large language models
        (served locally under the aliases grange-1 and holonyak-2) working with the Lean compiler;
        machine-checked by the Lean kernel; axioms audited.
      cost:
        wall_time: "not tracked"
        spend_usd: "not tracked"
        hardware: "local GPU servers"
      prompting_notes: "n/a"
  spend_usd: "not tracked"
  notes: >-
    No human mathematical review. TODO(owner): confirm this wording.
fidelity:
  divergences: "TODO"
review:
  status: unchecked
  reviewers: []
  notes: "Kernel-checked; standard axioms only."
alignment:
  statements:
    - source: "{prov}"
      lean: "{full}"
      module: "Solution"
      status: proved
acknowledgements: "Built on Mathlib."
"""

README_TEMPLATE = """\
# TODO: title ({id})

> TODO(review): confirm authorship, licence and the AI wording for this result.

## What is proved

TODO: plain-language account of `{full}` (Challenge.lean), including every hypothesis.

## Source of the statement

{prov}. TODO: say how the Challenge differs from it (attributes removed, imports replaced,
negation for a refutation, ...).

## Literature status

TODO: what was known before; is the result new? If novelty is not established, say so.

## AI involvement

The proof was produced by an autonomous multi-agent system of large language models (served
locally under the aliases `grange-1` and `holonyak-2`) and checked by the Lean kernel. No human
mathematician reviewed it. TODO(owner): confirm.

## Gaps and limitations

TODO

## Licence

Apache-2.0, see `LICENSE` at the repository root.
"""


def run(cmd, cwd, env, label, timings):
    t0 = time.time()
    r = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)
    dt = time.time() - t0
    timings.append((label, dt, r.returncode))
    tail = (r.stdout + r.stderr).strip().splitlines()[-25:]
    log(f"{label}: rc={r.returncode} in {dt:.1f}s")
    if r.returncode:
        print("\n".join(tail))
    return r


def lean_env():
    env = dict(os.environ)
    elan = env.get("ELAN_HOME")
    if elan:
        env["PATH"] = f"{elan}/bin:" + env["PATH"]
    rhel_ca = "/etc/pki/tls/certs/ca-bundle.crt"
    if not os.path.exists("/etc/ssl/certs/ca-certificates.crt") and os.path.exists(rhel_ca):
        env.setdefault("CURL_CA_BUNDLE", rhel_ca)  # see tools/PORTING.md, host notes
        env.setdefault("SSL_CERT_FILE", rhel_ca)
    return env


PIN = ((["taskset", "-c", os.environ["RESULTS_CPUS"]] if os.environ.get("RESULTS_CPUS") else [])
       + ["nice", "-n", "10"])


def axiom_check(proj, names, env, timings):
    probe = proj / ".lake" / "AxiomProbe.lean"
    probe.write_text("import Solution\n" + "".join(f"#print axioms {n}\n" for n in names))
    r = run(PIN + ["lake", "env", "lean", str(probe)], proj, env, "axioms", timings)
    out = r.stdout + r.stderr
    print(out.strip())
    bad = set(re.findall(r"\b(sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler)\b", out))
    ok = r.returncode == 0 and not bad and "depends on axioms" in out
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for m in re.finditer(r"depends on axioms: \[([^\]]*)\]", out):
        if {a.strip() for a in m.group(1).split(",")} - allowed:
            ok = False
    return ok


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--id", required=True)
    ap.add_argument("--file", required=True)
    ap.add_argument("--slug")
    ap.add_argument("--fc-root", default=str(DEFAULT_FC))
    ap.add_argument("--statements", default=str(DEFAULT_STATEMENTS))
    ap.add_argument("--catalog", default=str(DEFAULT_CATALOG))
    ap.add_argument("--template-project", default=str(ROOT / "results" / "erdos-409-part-i"))
    ap.add_argument("--build", action="store_true")
    ap.add_argument("--comparator", action="store_true")
    ap.add_argument("--force", action="store_true")
    args = ap.parse_args()
    args.slug = args.slug or re.sub(r"[^a-z0-9]+", "-", args.id.lower()).strip("-")[:60]
    cat = load_catalog(args.catalog)
    kind, text, decl, prov = statement_source(args, cat)
    items, full = build_statement(kind, text, decl)
    proof_text = Path(args.file).read_text()
    proj, compared = write_project(args, kind, items, full, prov, proof_text)
    timings = []
    env = lean_env()
    run([sys.executable, str(ROOT / "tools" / "check_sources.py"), str(proj.relative_to(ROOT))],
        ROOT, env, "check_sources", timings)
    ok = True
    if args.build:
        ok = run(PIN + ["lake", "build"], proj, env, "lake build", timings).returncode == 0
        if ok:
            ok = axiom_check(proj, [compared], env, timings)
            log(f"axioms: {'OK' if ok else 'FAIL'}")
    if args.comparator and ok:
        env2 = dict(env, SKIP_CACHE_GET="1")
        run(PIN + [str(ROOT / "tools" / "verify_comparator.sh"), str(proj)], ROOT, env2,
            "comparator", timings)
    for label, dt, rc in timings:
        print(f"  {label:15s} rc={rc} {dt:8.1f}s")
    log(f"done: {proj}  (review Challenge.lean and clear all TODOs before any submission)")


if __name__ == "__main__":
    main()
