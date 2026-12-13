#!/usr/bin/env bash
# Run after lake build. Limiting parallelism keeps memory usage predictable.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
for file in Spread/*.lean
do
  module=${file%.lean}
  leanchecker -v "${module//\//.}"
done
echo 'Kernel replay completed.'
