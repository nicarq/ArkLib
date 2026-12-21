import Pool.Baseline
import Pool.ExceptionAlt
import Pool.FewAltCap
import Pool.MarkAltCap

namespace PairedLanes.Referee

theorem bound_3115572 : Goal 3115572 := by
  apply bound_of_counts exception_mass marked_cap few_cap split_mass
  norm_num [allowance, tripleRate, pairsRate]

theorem bound_3024570 : Goal 3024570 := by
  apply bound_of_counts exception_alt MarkAlt.marked_union FewAlt.union_bound split_mass
  norm_num [allowance, tripleRate, pairsRate]

end PairedLanes.Referee
