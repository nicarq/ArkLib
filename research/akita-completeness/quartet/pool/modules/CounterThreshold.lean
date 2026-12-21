import Pool.ClimbBMarked
import Pool.ClimbAFew
import Pool.ExceptionalMass
import Pool.SplitMass
import Pool.Assembly

namespace PairedLanes.Counter

theorem exact_allowance :
    allowance (count exceptional) (count marked) (count few) (count PairedLanes.split) =
      (8219454142397 : ℚ) / 2826111456000000 := by
  rw [exception_mass, ClimbB.marked_mass, ClimbA.few_mass, split_mass]
  norm_num [allowance, tripleRate, pairsRate]

theorem impossible_2908397 : ¬ Goal 2908397 := by
  unfold Goal
  rw [exact_allowance]
  norm_num

theorem bound_2908398 : Goal 2908398 := by
  unfold Goal
  rw [exact_allowance]
  norm_num

end PairedLanes.Counter
