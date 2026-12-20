#!/bin/sh
set -eu
cd "$(dirname "$0")"
export VECLIB_MAXIMUM_THREADS="${VECLIB_MAXIMUM_THREADS:-4}"
export OPENBLAS_NUM_THREADS="${OPENBLAS_NUM_THREADS:-4}"
python axial/axial.py
python experiment.py
python noise.py
python controls.py
python offset.py
python verify.py
python equal_budget.py
python -B audit_data.py --write
