import Pool.Assembly
import Pool.ClimbBMarked
import Pool.ExceptionalMass
import Pool.FewAltCap
import Pool.SplitMass

namespace PairedLanes.ClimbB

theorem bound_2908442 : Goal 2908442 := by
  apply bound_of_counts exception_mass marked_mass.le FewAlt.union_bound split_mass
  norm_num [allowance, tripleRate, pairsRate]

end PairedLanes.ClimbB
