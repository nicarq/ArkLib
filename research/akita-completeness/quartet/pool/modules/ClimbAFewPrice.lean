import Pool.ClimbAFew
import Pool.RoutePrices

namespace PairedLanes.ClimbA

theorem bound_3024525 : Goal 3024525 := by
  apply bound_of_counts exception_mass MarkAlt.marked_union few_mass.le split_mass
  norm_num [allowance, tripleRate, pairsRate]

end PairedLanes.ClimbA
