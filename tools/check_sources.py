#!/usr/bin/env python3
"""Local pre-submission checks for every result project in this repository.

Checks (Palomar CONTRIBUTING sections 2.1-2.5, 6.1):
  * every regular .lean file (outside .git/.lake) starts with the `module` header
    (lakefile.lean exempt) and has at most 10,000 physical lines; no .lean symlinks;
  * each project's Challenge file: at most 1,000 lines and 100 KiB (warning above 300 / 32 KiB);
  * comparator.json shape: four required keys, only optional definition_names/enable_nanoda,
    permitted axioms within the three standard ones;
  * exactly one licence file at the repository root;
  * no committed build artefacts (.olean, .ilean, .o, ...);
  * text hygiene: no local paths (/home, /srv, /scratch), no e-mail addresses, no `@handle` credits, no words from the optional local list
    tools/banned_words.local (see BANNED_WORDS).

The module-header scanner and the line counter follow PalomarTemplate's
scripts/check-lean-sources.py (Apache-2.0), which follows PalomarSubmission.
This does not replace Palomar's verifier.

Usage: tools/check_sources.py [results/<slug> ...]   (default: whole repository)
"""
import json
import os
import re
import sys
from pathlib import Path

COMMENT_MARKER = re.compile(r"/-|-/")
# Lean 4 Init/Meta/Defs.lean identifier characters; Python Unicode classes
# are broader. A qualified identifier also continues across a dot.
ID_LETTER_LIKE = (
    r"\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9"
    r"\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
    r"\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f"
)
ID_FIRST = rf"A-Za-z_{ID_LETTER_LIKE}"
ID_REST = rf"{ID_FIRST}0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
IDENTIFIER_CONTINUATION = re.compile(rf"[{ID_REST}]|\.[{ID_FIRST}«]")


def has_module_header(text: str) -> bool:
    """Recognize the initial marker, without confusing comments with headers.

    Documentation comments are commands, not header whitespace. Do not strip a
    BOM or arbitrary Unicode whitespace: Lean's header parser does not either.
    This cheap check precedes installation; execute confirms with --deps-json.
    """
    index = 0
    while index < len(text):
        if text[index] in " \r\n":
            index += 1
        elif text.startswith("--", index):
            end = text.find("\n", index + 2)
            index = len(text) if end < 0 else end + 1
        elif text.startswith("/-", index) and not text.startswith(("/--", "/-!"), index):
            # Lean consumes the character after the plain opener before
            # scanning its body (unlike nested openers). Match its parser.
            index += 3
            depth = 1
            while depth:
                marker = COMMENT_MARKER.search(text, index)
                if marker is None:
                    break
                depth += 1 if marker.group() == "/-" else -1
                index = marker.end()
            if depth:
                return False
        else:
            return text.startswith("module", index) and (
                IDENTIFIER_CONTINUATION.match(text, index + 6) is None
            )
    return False


def physical_lines(text: str) -> int:
    """LF/CRLF lines; an unterminated final line counts, a final LF adds none."""
    return text.count("\n") + int(bool(text) and not text.endswith("\n"))


ROOT = Path(__file__).resolve().parents[1]
ARTEFACT_SUFFIXES = {".olean", ".ilean", ".a", ".bc", ".dll", ".dylib", ".o", ".obj", ".so", ".trace"}
LICENCE_NAMES = {n + s for n in ("license", "licence", "copying", "unlicense", "ofl")
                 for s in ("", ".md", ".markdown", ".txt")}
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
EMAIL = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
HANDLE = re.compile(r"(?<![\w`/])@[A-Za-z0-9][A-Za-z0-9-]{1,38}\b")
# Words that must not appear in the public tree (for example product names), one regular expression per line in the
# optional, uncommitted file tools/banned_words.local. Without that file this check is skipped.
def _banned():
    f = Path(__file__).with_name("banned_words.local")
    words = [w.strip() for w in f.read_text().splitlines() if w.strip() and not w.startswith("#")] if f.exists() else []
    return re.compile(r"\b(" + "|".join(words) + r")\b", re.IGNORECASE) if words else re.compile(r"(?!x)x")
BANNED_WORDS = _banned()
# Local machine paths must not leak into the public tree.
PRIVATE_PATH = re.compile(r"(?<![\w.])/(home|srv|scratch)/[A-Za-z0-9_.-]+")
TEXT_SUFFIXES = {".lean", ".md", ".yaml", ".yml", ".json", ".toml", ".py", ".sh", ".txt"}
SKIP_TEXT = {"lake-manifest.json"}


def walk(root):
    for directory, subdirs, names in os.walk(root, followlinks=False):
        subdirs[:] = sorted(d for d in subdirs if d not in {".git", ".lake"}
                            and not (Path(directory) / d).is_symlink())
        for name in sorted(names):
            yield Path(directory) / name


def projects(root):
    return sorted(p.parent for p in root.glob("results/*/comparator.json"))


def check_lean(path, rel, errors, warnings):
    if path.is_symlink():
        errors.append(f"{rel}: .lean symbolic links are rejected")
        return
    try:
        text = path.read_bytes().decode("utf-8")
    except UnicodeDecodeError:
        errors.append(f"{rel}: not valid UTF-8")
        return
    if path.name != "lakefile.lean" and not has_module_header(text):
        errors.append(f"{rel}: must start with the `module` header")
    lines = physical_lines(text)
    if lines > 10_000:
        errors.append(f"{rel}: {lines} lines > 10,000; split into smaller modules")
    return lines


def check_project(proj, errors, warnings, info):
    rel = proj.relative_to(ROOT)
    for name in ("lean-toolchain", "lake-manifest.json", "comparator.json", "formalization.yaml"):
        if not (proj / name).is_file():
            errors.append(f"{rel}: missing {name}")
    lakefiles = [n for n in ("lakefile.toml", "lakefile.lean") if (proj / n).is_file()]
    if len(lakefiles) != 1:
        errors.append(f"{rel}: needs exactly one of lakefile.toml / lakefile.lean, found {lakefiles}")
    try:
        cfg = json.loads((proj / "comparator.json").read_text(encoding="utf-8"))
    except Exception as e:  # noqa: BLE001
        errors.append(f"{rel}/comparator.json: unreadable: {e}")
        return
    required = {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
    extra = set(cfg) - required - {"definition_names", "enable_nanoda"}
    if required - set(cfg):
        errors.append(f"{rel}/comparator.json: missing keys {sorted(required - set(cfg))}")
    if extra:
        errors.append(f"{rel}/comparator.json: keys not accepted by Palomar: {sorted(extra)}")
    if not cfg.get("theorem_names"):
        errors.append(f"{rel}/comparator.json: theorem_names must be nonempty")
    if set(cfg.get("permitted_axioms", [])) - ALLOWED_AXIOMS:
        errors.append(f"{rel}/comparator.json: permitted_axioms beyond {sorted(ALLOWED_AXIOMS)}")
    for key in ("challenge_module", "solution_module"):
        mod = cfg.get(key, "")
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*", mod or ""):
            errors.append(f"{rel}/comparator.json: bad module name {mod!r}")
            continue
        f = proj / (mod.replace(".", "/") + ".lean")
        if not f.is_file():
            errors.append(f"{rel}: module file {f.relative_to(ROOT)} not found")
            continue
        if key == "challenge_module":
            data = f.read_bytes()
            n = physical_lines(data.decode("utf-8", "replace"))
            info.append(f"{f.relative_to(ROOT)}: Challenge {n} lines, {len(data)} bytes")
            if n > 1000 or len(data) > 100 * 1024:
                errors.append(f"{f.relative_to(ROOT)}: Challenge exceeds 1,000 lines / 100 KiB")
            elif n > 300 or len(data) > 32 * 1024:
                warnings.append(f"{f.relative_to(ROOT)}: Challenge over 300 lines / 32 KiB (Palomar warns)")
            if not re.search(r"^\s*(public\s+)?import\s+Mathlib", data.decode("utf-8", "replace"), re.M):
                warnings.append(f"{f.relative_to(ROOT)}: no Mathlib import found; check Challenge imports")
            for line in data.decode("utf-8", "replace").splitlines():
                m = re.match(r"\s*(public\s+)?import\s+(\S+)", line)
                if m and not m.group(2).startswith(("Mathlib", "Init", "Std", "Lean")):
                    errors.append(f"{f.relative_to(ROOT)}: Challenge imports non-Mathlib module {m.group(2)}")


def main(argv):
    errors, warnings, info = [], [], []
    root = ROOT
    licences = [p.name for p in root.iterdir() if p.is_file() and p.name.lower() in LICENCE_NAMES]
    if len(licences) != 1:
        errors.append(f"repository root must hold exactly one licence file, found {licences}")
    targets = [ROOT / a for a in argv] if argv else [root]
    for target in targets:
        for path in walk(target):
            rel = path.relative_to(ROOT)
            if path.suffix in ARTEFACT_SUFFIXES:
                errors.append(f"{rel}: compiled artefact must not be committed")
            if path.suffix == ".lean":
                n = check_lean(path, rel, errors, warnings)
                if n is not None:
                    info.append(f"{rel}: {n} lines")
            if path.suffix in TEXT_SUFFIXES and path.name not in SKIP_TEXT and path.is_file() \
                    and path.name != "check_sources.py":
                text = path.read_text(encoding="utf-8", errors="replace")
                for i, line in enumerate(text.splitlines(), 1):
                    if EMAIL.search(line):
                        errors.append(f"{rel}:{i}: e-mail address")
                    if BANNED_WORDS.search(line):
                        errors.append(f"{rel}:{i}: banned word: {BANNED_WORDS.search(line).group(0)}")
                    if PRIVATE_PATH.search(line):
                        errors.append(f"{rel}:{i}: local path {PRIVATE_PATH.search(line).group(0)}")
                    if path.suffix in {".lean", ".md", ".yaml"} and HANDLE.search(line):
                        warnings.append(f"{rel}:{i}: possible personal handle {HANDLE.search(line).group(0)}")
    for proj in projects(root):
        if not argv or any(str(proj).startswith(str(t)) or str(t).startswith(str(proj)) for t in targets):
            check_project(proj, errors, warnings, info)
    for m in info:
        print("info:", m)
    for m in warnings:
        print("warning:", m)
    for m in errors:
        print("error:", m)
    print("check_sources:", "FAIL" if errors else "PASS", f"({len(errors)} errors, {len(warnings)} warnings)")
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
