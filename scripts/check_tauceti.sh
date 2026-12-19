#!/usr/bin/env bash
# Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
#
# Checks that `TauCeti/` is exactly the upstream copy recorded in `TauCeti/SHA256SUMS`, plus the
# local changes in `TauCeti/local-changes.patch` and nothing else: the patch is reverse-applied
# to a scratch copy, after which every listed file must be present and byte-identical to upstream,
# and no other `.lean` file may be there. The checksums were computed from the upstream repository
# at the commit named in `TauCeti/README.md`, not from this copy. Run from the repository root.
set -euo pipefail

sums=TauCeti/SHA256SUMS
patchfile=TauCeti/local-changes.patch

listed=$(awk '{print $2}' "$sums" | LC_ALL=C sort)
present=$(find TauCeti -name '*.lean' | LC_ALL=C sort)
if [ "$listed" != "$present" ]; then
  echo "TauCeti/ holds .lean files not listed in $sums, or misses listed ones:" >&2
  diff <(echo "$listed") <(echo "$present") >&2 || true
  exit 1
fi

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/TauCeti"
cp -R TauCeti/. "$scratch/TauCeti/"
patched=$(grep -c '^diff --git ' "$patchfile" || true)
if [ "$patched" -gt 0 ]; then
  (cd "$scratch" && patch -R -p1 -s --no-backup-if-mismatch < "$OLDPWD/$patchfile") || {
    echo "$patchfile does not reverse-apply cleanly: TauCeti/ differs from upstream + patch" >&2
    exit 1
  }
fi

if command -v sha256sum >/dev/null; then
  (cd "$scratch" && sha256sum --quiet -c "$OLDPWD/$sums")
else
  (cd "$scratch" && shasum -a 256 --quiet -c "$OLDPWD/$sums")
fi
echo "TauCeti/: $(echo "$listed" | wc -l | tr -d ' ') files, identical to upstream" \
  "except the $patched patched in $patchfile"
