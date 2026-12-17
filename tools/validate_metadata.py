#!/usr/bin/env python3
"""Check a result's formalization.yaml against Palomar's mechanically checked fields.

Implements the rules of Palomar CONTRIBUTING section 3.1 (project, classification, automation,
review) and 3.2 (maintainers, sources, result origin), plus: licence identifier equals the root
LICENSE (Apache-2.0 here), no TEMPLATE values, and placeholder people are reported as warnings.
Optionally checks arXiv / MSC2020 codes against Palomar's taxonomy snapshots
(PalomarSubmission/taxonomies) when --taxonomies DIR is given.

Usage: tools/validate_metadata.py results/<slug>/formalization.yaml [--taxonomies DIR]
Needs PyYAML.
"""
import json
import sys
from pathlib import Path

import yaml

RELATIONSHIPS = {"formalizes", "adapts", "independently-proves", "background", "other"}
SOURCE_TYPES = {"paper", "book", "web discussion", "folklore", "original-proof", "other"}
PLACEHOLDER = "to be confirmed"


class UniqueKeyLoader(yaml.SafeLoader):
    pass


def _no_dupes(loader, node, deep=False):
    keys = set()
    for key_node, _ in node.value:
        if key_node.tag == "tag:yaml.org,2002:merge":
            raise yaml.constructor.ConstructorError(None, None, "YAML merge keys are not accepted",
                                                    key_node.start_mark)
        key = loader.construct_object(key_node, deep=deep)
        if key in keys:
            raise yaml.constructor.ConstructorError(None, None, f"duplicate key {key!r}",
                                                    key_node.start_mark)
        keys.add(key)
    return loader.construct_mapping(node, deep)


UniqueKeyLoader.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG, _no_dupes)


def nonempty_str(x):
    return isinstance(x, str) and x.strip() != ""


def names(x):
    if isinstance(x, str):
        x = [x]
    if not isinstance(x, list) or not x:
        return None
    out = []
    for item in x:
        if isinstance(item, dict):
            item = item.get("name")
        if not nonempty_str(item):
            return None
        out.append(item)
    return out


def main(argv):
    if not argv:
        print(__doc__)
        return 2
    path = Path(argv[0])
    tax = None
    if "--taxonomies" in argv:
        tax = Path(argv[argv.index("--taxonomies") + 1])
    errors, warnings = [], []
    raw = path.read_bytes()
    if len(raw) > 256 * 1024:
        errors.append("file larger than 256 KiB")
    if b"TEMPLATE" in raw:
        errors.append("TEMPLATE placeholder values remain")
    try:
        d = yaml.load(raw.decode("utf-8"), Loader=UniqueKeyLoader)
    except Exception as e:  # noqa: BLE001
        print(f"error: {path}: {e}")
        return 1
    if not isinstance(d, dict):
        print(f"error: {path}: top level must be a mapping")
        return 1
    p = d.get("project") or {}
    if not nonempty_str(p.get("name")) or len(p.get("name", "")) > 300:
        errors.append("project.name: nonempty string of at most 300 characters required")
    if not nonempty_str(p.get("description")) or len(p.get("description", "")) > 10000:
        errors.append("project.description: nonempty string of at most 10,000 characters required")
    for key in ("authors", "responsible_maintainers"):
        n = names(p.get(key))
        if n is None:
            errors.append(f"project.{key}: nonempty list of names required")
        elif any(PLACEHOLDER in s for s in n):
            warnings.append(f"project.{key}: placeholder name still present: {n}")
    root = path.resolve()
    while root != root.parent and not (root / ".git").exists():
        root = root.parent
    if p.get("license") != "Apache-2.0":
        errors.append("project.license must be Apache-2.0 (the root LICENSE file)")
    cl = d.get("classification") or {}
    arxiv, msc = cl.get("arxiv"), cl.get("msc2020", [])
    if not isinstance(arxiv, list) or not 1 <= len(arxiv) <= 8 or len(set(arxiv)) != len(arxiv):
        errors.append("classification.arxiv: one to eight distinct codes required")
    if not isinstance(msc, list) or len(msc) > 8 or len(set(msc)) != len(msc):
        errors.append("classification.msc2020: up to eight distinct codes")
    if tax:
        a = json.dumps(json.loads((tax / "arxiv-categories.json").read_text()))
        m = json.dumps(json.loads((tax / "msc2020-codes.json").read_text()))
        for c in arxiv or []:
            if f'"{c}"' not in a:
                errors.append(f"unknown arXiv code {c}")
        for c in msc or []:
            if f'"{c}"' not in m:
                errors.append(f"unknown MSC2020 code {c}")
    meths = (d.get("automation") or {}).get("methods")
    if not isinstance(meths, list) or not meths or not all(
            isinstance(m, dict) and nonempty_str(m.get("method")) for m in meths):
        errors.append("automation.methods: nonempty list of mappings with a nonempty method")
    if not nonempty_str((d.get("review") or {}).get("status")):
        errors.append("review.status: nonempty string required")
    src = d.get("sources")
    if not isinstance(src, list) or not src:
        errors.append("sources: nonempty list required")
        src = []
    for i, s in enumerate(src):
        if not isinstance(s, dict) or not nonempty_str(s.get("title")):
            errors.append(f"sources[{i}]: title required")
            continue
        if s.get("relationship") not in RELATIONSHIPS:
            errors.append(f"sources[{i}]: relationship must be one of {sorted(RELATIONSHIPS)}")
        if "type" in s and s["type"] not in SOURCE_TYPES:
            errors.append(f"sources[{i}]: type must be one of {sorted(SOURCE_TYPES)}")
        for c in s.get("contributors", []) or []:
            if not (isinstance(c, dict) and nonempty_str(c.get("name")) and nonempty_str(c.get("role"))
                    and len(c["role"]) <= 200):
                errors.append(f"sources[{i}].contributors: name and role (<= 200 chars) required")
    originals = [s for s in src if isinstance(s, dict) and s.get("type") == "original-proof"]
    rels = [s.get("relationship") for s in src if isinstance(s, dict)]
    if originals:
        if not all(r in {"background", "other"} for r in rels) or \
                not all(s.get("relationship") == "other" for s in originals):
            errors.append("sources: original-proof mode needs relationship other on it and only background/other elsewhere")
        origin = "original"
    elif any(r in {"formalizes", "adapts", "independently-proves"} for r in rels):
        origin = "source-based"
    else:
        errors.append("sources: neither original nor source-based (see CONTRIBUTING 3.2)")
        origin = "invalid"
    for w in warnings:
        print("warning:", w)
    for e in errors:
        print("error:", e)
    print(f"validate_metadata: {'FAIL' if errors else 'PASS'} (result_origin={origin}, "
          f"{len(errors)} errors, {len(warnings)} warnings)")
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
