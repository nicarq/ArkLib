#!/bin/bash
# Assembles ../SmallTerms.lean: Model.lean verbatim, then the small-terms part.
set -eu
cd "$(dirname "$0")"
cat ../Model.lean part_small.lean > ../SmallTerms.lean
