#!/usr/bin/env bash
# Check the complete registered source closure without compiled cache artifacts.
set -euo pipefail
cd "$(dirname "$0")/.."
formal_root="$PWD"
target=examples/native_nerve_mvp_qualification.lp

# Every grouped target must actually be checked through this import closure.
python3 - "$target" <<'PY'
from pathlib import Path
import sys
sys.path.insert(0, "scripts")
from check_registry import ROOT, input_hashes, load_registry
registry = load_registry()
groups = [g for g in registry["isolatedGroups"]
          if g["id"] == "SPECIAL_NATIVE_NERVE_MVP_CHECK_FILES"]
if len(groups) != 1:
    raise SystemExit("native nerve check group is missing or ambiguous")
covered = set(input_hashes([Path(sys.argv[1])], ROOT))
missing = set(groups[0]["targets"]) - covered
if missing:
    raise SystemExit(f"native nerve aggregate omits registered targets: {sorted(missing)}")
PY

stage_root="$(mktemp -d /tmp/emdash-native-nerve.XXXXXX)"
mkdir -p "$stage_root/examples"
cleanup() {
  case "$stage_root" in
    /tmp/emdash-native-nerve.??????) ;;
    *) printf 'unexpected temporary path: %s\n' "$stage_root" >&2; return 1 ;;
  esac
  local file
  for file in "$stage_root"/*.lp "$stage_root"/*.lpo \
      "$stage_root"/*.lpi "$stage_root"/*.lpj \
      "$stage_root"/lambdapi.pkg "$stage_root"/examples/*.lp \
      "$stage_root"/examples/*.lpo "$stage_root"/examples/*.lpi \
      "$stage_root"/examples/*.lpj; do
    if [[ -f "$file" || -L "$file" ]]; then unlink -- "$file"; fi
  done
  rmdir -- "$stage_root/examples" "$stage_root"
}
trap cleanup EXIT
cp lambdapi.pkg ./*.lp "$stage_root/"
cp examples/*.lp "$stage_root/examples/"
cd "$stage_root"
# The pinned checker accepts the core but asserts while serializing its .lpo.
# Source checking already qualifies this complete closure within the named
# profile; it retains subject reduction and does not rely on cached objects.
python3 "$formal_root/scripts/check_staged_target.py" "$target"
