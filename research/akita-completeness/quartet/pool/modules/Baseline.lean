import Pool.Assembly
import Pool.ExceptionalMass
import Pool.FewCap
import Pool.MarkCap
import Pool.SplitMass

namespace PairedLanes

theorem bound_4000000 : Goal 4000000 :=
  baseline_of_counts exception_mass marked_cap few_cap split_mass

end PairedLanes
