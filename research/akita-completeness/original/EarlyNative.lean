import EarlyRoot
import EarlyFold

open Finset EarlyRows
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock

private def rootCell (x : Vector) (r : Fin 1024) (p : Fin 2560) (j : Fin 2048) : ℤ :=
  x (r.val * 2560 * 2048 + (p.val * 2048 + j.val))

private def rootTerm (x : Vector) (p : Fin 2560) (k : Fin 2048) (r : Fin 1024)
    (c : Fin (2 ^ 128)) : ℝ :=
  ∑ i : Fin 64, ((rootMask c.val i.val : ℤ) : ℝ) *
    ((tw (rootCell x r p) k ⟨i.val * 32, by omega⟩ : ℤ) : ℝ)

private theorem root_term_bound {x : Vector} (hx : DigitSource 64 x)
    (p : Fin 2560) (k : Fin 2048) (r : Fin 1024) (θ : ℝ) :
    uE (Fin (2 ^ 128)) (fun c => Real.exp (θ * rootTerm x p k r c)) ≤
      Real.exp (θ ^ 2 * (71 * 4096) / 2) := by
  have he (j : Fin 2048) : rootCell x r p j ^ 2 ≤ 4096 := by
    unfold rootCell
    have h := hx (r.val * 2560 * 2048 + (p.val * 2048 + j.val))
    norm_num at h
    nlinarith [h.1, h.2]
  exact root_mgf (fun i => ((tw (rootCell x r p) k ⟨i.val * 32, by omega⟩ : ℤ) : ℝ))
    (fun _ => by exact_mod_cast tw_sq_le _ k _ he) θ

private theorem root_identity (x : Vector) (a : Attempt 0) (p : Fin 2560) (k : Fin 2048) :
    ((coefficient root x (candidate 0 a) p k : ℤ) : ℝ) =
      ∑ r : Fin 1024, rootTerm x p k r (a r) := by
  erw [coefficient_eq, Int.cast_sum]
  refine sum_congr rfl fun r _ => ?_
  have hm : (fun i : Fin 2048 => expanded root (candidate 0 a) r.val i.val) =
      AkitaOffset.C1.embed 64 32 2048 (fun i => rootMask (a r).val i.val) := by
    funext i
    have hc : candidate 0 a r.val = rootMask (a r).val := by
      simpa only [↓reduceIte] using candidate_val a r
    have hd : root.degree / root.carrier = 32 := by decide
    have hi : i.val / 32 < 64 := by omega
    simp only [expanded, hc, hd, AkitaOffset.C1.embed, hi, and_true]
    split <;> rfl
  change ((AkitaOffset.C1.negMul (fun i : Fin 2048 => expanded root (candidate 0 a) r.val i.val)
    (rootCell x r p) k : ℤ) : ℝ) = _
  rw [hm, negMul_embed 64 32 (by decide) (by decide)]
  push_cast
  rfl

theorem root_admission {x : Vector} (hx : DigitSource 64 x) :
    1 - 0.003279282600 ≤ admission 0 x := by
  let z (a : Attempt 0) := coefficient root x (candidate 0 a)
  have h := hoeffding_rows (R := 1024) (P := 2560) (d := 2048) (by decide)
    (α := Fin (2 ^ 128)) z (rootTerm x) (root_identity x)
    (v := 71 * 4096) (by norm_num) (root_term_bound hx)
    (-149796) 112347 (by norm_num) (by norm_num)
  refine le_trans ?_ (early_admission (h := 0) (by decide) x
    (fun a => AkitaOffset.C1.InRange (-149796) 112347 (z a))
    (fun _ ha => inRange_grid (s := root) ha))
  refine sub_le_sub_left (h.trans ?_) 1
  have h1 := exp_neg_le (x := 112348 ^ 2 / (2 * (1024 * (71 * 4096)))) (by norm_num)
  have h2 := exp_neg_le (x := 149797 ^ 2 / (2 * (1024 * (71 * 4096)))) (by norm_num)
  have hc := Rat.cast_le (K := ℝ) |>.mpr cert0
  push_cast at h1 h2 hc ⊢
  norm_num at h1 h2 hc ⊢
  linarith

end AkitaOriginal.Stock
