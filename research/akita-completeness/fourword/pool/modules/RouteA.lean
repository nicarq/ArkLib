import Pool.PlaneLabels
import Pool.Orbit

namespace FourWord.RouteA

theorem bound_4 : Goal 4 := by
  intro F _ ns s
  exact split_of_turn ns fun _ hx => Orbit.turn_mem s hx

end FourWord.RouteA
