#!/usr/bin/env bash
# Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
#
# Checks that `TauCeti/` is exactly the upstream copy recorded in `TauCeti/SHA256SUMS`:
# every listed file is present and byte-identical to upstream, and no other `.lean` file is there.
# The checksums were computed from the upstream repository at the commit named in
# `TauCeti/README.md`, not from this copy. Run from the repository root.
set -euo pipefail

sums=TauCeti/SHA256SUMS
if command -v sha256sum >/dev/null; then
  sha256sum --quiet -c "$sums"
else
  shasum -a 256 --quiet -c "$sums"
fi

listed=$(awk '{print $2}' "$sums" | LC_ALL=C sort)
present=$(find TauCeti -name '*.lean' | LC_ALL=C sort)
if [ "$listed" != "$present" ]; then
  echo "TauCeti/ holds .lean files not listed in $sums, or misses listed ones:" >&2
  diff <(echo "$listed") <(echo "$present") >&2 || true
  exit 1
fi
echo "TauCeti/: $(echo "$listed" | wc -l | tr -d ' ') files, identical to upstream"
