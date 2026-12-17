#!/usr/bin/env bash
# Run the toolchain's `lake comparator` on one result project the way Palomar does:
# drop `enable_nanoda`, register the toolchain's bundled independent kernels (NanoDa, con-ron).
# Adapted from PalomarTemplate scripts/verify-comparator.sh (Apache-2.0).
# Usage: tools/verify_comparator.sh results/<slug>      (needs bwrap, lake, lean, python3)
set -euo pipefail
project=${1:?usage: verify_comparator.sh results/<slug>}
cd "$project"

for required_command in bwrap lake lean python3; do
  if ! command -v "$required_command" >/dev/null 2>&1; then
    echo "error: $required_command is required to run lake comparator" >&2
    exit 1
  fi
done

toolchain=$(tr -d '[:space:]' < lean-toolchain)
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  if [ ! -x "$prefix/bin/$tool" ]; then
    echo "error: toolchain $toolchain does not bundle $tool (Palomar needs >= v4.35.0-rc2)" >&2
    exit 1
  fi
done

config=$(mktemp "${TMPDIR:-/tmp}/palomar-comparator.XXXXXX")
trap 'rm -f "$config"' EXIT
python3 - comparator.json "$config" "$prefix" <<'PY'
import json, pathlib, sys
source, destination, prefix = sys.argv[1:]
config = json.loads(pathlib.Path(source).read_text(encoding="utf-8"))
if not isinstance(config, dict):
    sys.exit(f"error: {source} must contain one JSON object")
if "external_kernels" in config:
    sys.exit(f"error: {source}: external_kernels is not a submitter field; Palomar rejects it")
config.pop("enable_nanoda", None)
config["external_kernels"] = {
    "nanoda": [f"{prefix}/bin/nanoda_bin"],
    "con-ron": [f"{prefix}/bin/con-ron"],
}
pathlib.Path(destination).write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
PY

if [ "${SKIP_CACHE_GET:-0}" != 1 ]; then lake exe cache get; fi
lake comparator --config "$config" ${COMPARATOR_EXTRA_ARGS:-}
