#!/bin/sh
# Run from Finder on macOS, or with sh Verify.command on a Unix shell.
set -eu
cd "$(dirname "$0")"
if [ -x .lake/toolchain/bin/lake ]; then
    export PATH="$PWD/.lake/toolchain/bin:$PATH"
elif ! command -v lake >/dev/null 2>&1; then
    echo 'Lake was not found. Install elan to use the version pinned in lean-toolchain.' >&2
    exit 1
fi
lean --version
if [ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]; then
    lake exe cache get
fi
lake build Proof.Complete
lake env lean Audit.lean
printf '\nBuild and audit finished. See README.md for the hypotheses of the theorems.\n'
