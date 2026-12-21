import Pool.ClimbAFew
import Pool.ClimbBMarked
import Pool.Assembly
import Pool.ExceptionalMass
import Pool.SplitMass

namespace PairedLanes.ClimbA

theorem bound_2908398 : Goal 2908398 := by
  apply bound_of_counts exception_mass ClimbB.marked_mass.le few_mass.le split_mass
  norm_num [allowance, tripleRate, pairsRate]

end PairedLanes.ClimbA
