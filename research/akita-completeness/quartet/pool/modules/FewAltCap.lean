import Pool.FewAltMass
import Pool.FewAltCover
import Pool.MarkAltCap

namespace PairedLanes

open MarkAlt FewAlt

theorem FewAlt.union_bound : count few ≤ 1235968 := by
  have abc := three_eq.le
  have abd := (swap34 _).trans_le abc
  have acd := (swap23 _).trans_le abd
  have bcd := (swap12 _).trans_le acd
  have ab_cd := two_pairs.le
  have ac_bd := (swap23 _).trans_le ab_cd
  have ad_bc := (swap34 _).trans_le ac_bd
  have triples := add_cap (add_cap (add_cap abc abd) acd) bcd
  refine le_trans ?_ (add_cap (add_cap (add_cap triples ab_cd) ac_bd) ad_bc)
  unfold count
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
  by_cases h : few a b c d
  · rw [ite_eq_left h, ite_eq_left (cases_of_few a b c d h)]
  · rw [ite_eq_right h]
    exact Nat.zero_le _

theorem few_alt : count few ≤ 1404928 :=
  FewAlt.union_bound.trans (by decide)

end PairedLanes
