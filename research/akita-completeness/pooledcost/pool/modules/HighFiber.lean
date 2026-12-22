import Pool.WidthRank
import Pool.ResidueRank

namespace PooledCost.HighFiber

open Module Submodule LinearMap

variable {F X Y Z : Type} [Field F] [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
  [FiniteDimensional F X] [FiniteDimensional F Y]

theorem account (H : Submodule F (X × Y)) (f : X →ₗ[F] Z) (d : ℕ)
    (cost : finrank F (X × Y) ≤ finrank F H + d) :
    finrank F f.range + finrank F Y ≤
      finrank F ((H.map (fst F X Y)).map f) +
      finrank F (H ⊓ ker (fst F X Y) : Submodule F (X × Y)) + d := by
  have a := WidthRank.restricted H (fst F X Y)
  have b := WidthRank.restricted (H.map (fst F X Y)) f
  have c := finrank_range_add_finrank_ker f
  have t := finrank_mono
    (show H.map (fst F X Y) ⊓ ker f ≤ ker f from inf_le_right)
  rw [finrank_prod] at cost
  omega

theorem split_budget (h r : ℕ) (regain : 3072 + h ≤ r + 8694) :
    (h ≤ 7000 ∧ 4096 + 4*h + 672 ≤ 32*1024) ∨
      (7000 < h ∧ 4096 + 4*h + 672 ≤ 32*r) := by omega

theorem spend (H T : Submodule F X) (p : X →ₗ[F] Y)
    (G : Submodule F Y) (s : Y ≃ₗ[F] Y)
    (base : T ≤ H) (stable : (T.map p).map s.toLinearMap ≤ T.map p)
    (separate : Disjoint G (G.map s.toLinearMap)) :
    2 * finrank F ↥(G ⊓ H.map p) + finrank F (T.map p) ≤ 2 * finrank F (H.map p) := by
  have sm := ResidueRank.paired G (H.map p) s separate
  have eq := finrank_sup_add_finrank_inf_eq (H.map p) ((H.map p).map s.toLinearMap)
  rw [s.finrank_map_eq] at eq
  have incl := map_mono (f := p) base
  have h := finrank_mono (le_inf (stable.trans incl) (map_mono incl (f := s.toLinearMap)))
  rw [s.finrank_map_eq] at h
  omega

theorem prune (H T : Submodule F X) (p q : X →ₗ[F] Y)
    (G J : Submodule F Y) (s : Y ≃ₗ[F] Y)
    (base : T ≤ H) (native : finrank F T ≤ 2048)
    (ordinary : finrank F H ≤ finrank F T + 6646)
    (st : (T.map p).map s.toLinearMap ≤ T.map p)
    (st' : ((T ⊓ ker p).map q).map s.toLinearMap ≤ (T ⊓ ker p).map q)
    (sep : Disjoint G (G.map s.toLinearMap))
    (sep' : Disjoint J (J.map s.toLinearMap)) :
    finrank F ↥(G ⊓ H.map p) + finrank F ↥(J ⊓ (H ⊓ ker p).map q) ≤ 7670 := by
  have incl := inf_le_inf_right (ker p) base
  have first := spend H T p G s base st sep
  have second := spend (H ⊓ ker p) (T ⊓ ker p) q J s incl st' sep'
  have r := WidthRank.restricted H p
  have t := WidthRank.restricted T p
  have u := WidthRank.restricted (H ⊓ ker p) q
  have v := WidthRank.restricted (T ⊓ ker p) q
  have last := finrank_mono (inf_le_inf_right (ker q) incl)
  omega

theorem sign_budget (s t : ℕ) (total : s + t ≤ 7670) :
    (2048 + 8*s + 40 ≤ 32*1024) ∨ (2048 + 8*t + 40 ≤ 32*1024) := by omega

end PooledCost.HighFiber
