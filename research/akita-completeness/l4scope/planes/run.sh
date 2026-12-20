#!/bin/sh
# Reproduce planes.md. Run in an empty directory that holds constant.bin,
# alternating.bin and field.bin staged as in l4scope/l4.md.
# Usage: sh run.sh /path/to/research/akita-completeness
set -e
A=$1
P=$A/l4scope/planes
python3 -B $P/charge.py >charge.log
python3 -B $P/structured.py constant.bin .
c++ -std=c++17 -O3 -Wall -Wextra -Werror $P/planes.cpp -o planes
for n in constant alternating field even even0 mult4 mult4c mult8 mult8c mult16 offset row16 row16mix repeat onerow thin; do
  ./planes $n.bin $n 200000 1
  python3 -B $P/bound.py $n
done >bound.log
