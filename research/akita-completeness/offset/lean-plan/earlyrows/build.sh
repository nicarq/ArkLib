#!/bin/bash
# Assembles ../EarlyRows.lean. The Model and TopRows blocks are copied verbatim from their files.
set -eu
cd "$(dirname "$0")"
{
  cat p0_header.lean
  printf '\nnamespace TopRows\n\nopen Finset\n\n'
  sed -n '27,222p' ../TopRows.lean
  printf '\nsection CylSum\n\n'
  sed -n '647,660p' ../TopRows.lean
  printf '\nend CylSum\n\nend TopRows\n\n'
  cat p1_numerics.lean
  printf '\n'
  cat p1b_certs01.lean
  printf '\n'
  cat p1c_cert2.lean
  printf '\nopen Finset\nopen scoped Classical\n\nnoncomputable section\n\n'
  python3 -I extract_model.py ../Model.lean
  printf '\n'
  cat p3_tools.lean
  printf '\n'
  cat p4_hoeffding.lean
  printf '\n'
  cat p5_colex.lean
  printf '\n'
  cat p6_row2.lean
  printf '\nend\n\n'
  cat p7_footer.lean
} > ../EarlyRows.lean
