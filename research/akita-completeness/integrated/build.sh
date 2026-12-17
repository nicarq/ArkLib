#!/bin/bash
set -euo pipefail
lean="$1"
build_proof_module(){
    nice -n 13 "$lean" -j2 -DwarningAsError=true -o "$1.olean" "$1.lean"
}
for module in \
    FormalConjecturesForMathlib/Probability/FiniteMethod \
    PaperLib/Topology/MetricSpace/NaorNeimanAssouad/WeightedLocalLemma \
    PaperLib/Probability/Concentration/FiniteDoobFreedman \
    OAI/Combinatorics/BalancedRyser/Probability/ConditionalMGFStep \
    OAI/Combinatorics/BalancedRyser/Probability/WithoutReplacementCoupling \
    Retry ColexSupport ColumnTail Price FiniteInput Staircase Profile FirstSuccess Admission Endpoint Integrated
do
    build_proof_module "$module"
done
