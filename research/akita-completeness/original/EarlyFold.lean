import EarlyRows
import EarlyCells
import First

open Finset
open scoped Classical

noncomputable section
namespace AkitaOriginal.Stock

theorem product_eq {d : ℕ} (x y : Vector) (k : Fin d) :
    reduced d (formal d x y) k.val =
    AkitaOffset.C1.negMul (fun i => x i.val) (fun j => y j.val) k := by
  rw [EarlyRows.negMul_eq, reduced, formal, formal, sum_range, sum_range, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [EarlyRows.tw_eq]
  have hi := i.isLt
  have hk := k.isLt
  by_cases h : i.val ≤ k.val
  · have h' : i ≤ k := h
    simp [h, h', EarlyRows.flip, show k.val < i.val + d by omega, show ¬ k.val + d < i.val + d by omega]
  · have h' : ¬ i ≤ k := h
    simp [h, h', EarlyRows.flip, show i.val ≤ k.val + d by omega, show k.val + d < i.val + d by omega]

def coefficient (s : Level) (x : Vector) (m : Mask) (p : Fin s.columns) (k : Fin s.degree) : ℤ :=
  response s x m (p.val * s.degree + k.val)

theorem coefficient_eq {s : Level} (x : Vector) (m : Mask) (p : Fin s.columns) (k : Fin s.degree) :
    coefficient s x m p k = ∑ r : Fin s.blocks,
      AkitaOffset.C1.negMul (fun i => expanded s m r.val i.val)
        (fun j => x (r.val * s.columns * s.degree + (p.val * s.degree + j.val))) k := by
  have hk := k.isLt
  have hd : 0 < s.degree := by omega
  have hdiv : (p.val * s.degree + k.val) / s.degree = p.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hk, Nat.zero_add]
  have hmod : (p.val * s.degree + k.val) % s.degree = k.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  unfold coefficient response
  simp only [hdiv, hmod, sum_range]
  exact sum_congr rfl fun _ _ => product_eq _ _ _

theorem inRange_grid {s : Level} {x : Vector} {m : Mask} {lo hi : ℤ}
    (h : AkitaOffset.C1.InRange lo hi (coefficient s x m)) :
    inRange (s.columns * s.degree) lo hi (response s x m) := by
  intro i hi'
  have hi := mem_range.mp hi'
  have hd : 0 < s.degree := Nat.pos_of_ne_zero fun he => by simp [he] at hi
  have hp : i / s.degree < s.columns := (Nat.div_lt_iff_lt_mul hd).mpr hi
  have he := h ⟨_, hp⟩ ⟨_, Nat.mod_lt i hd⟩
  simpa only [coefficient, Nat.mul_comm (_ / _), Nat.div_add_mod] using he

def candidate (h : ℕ) (a : Attempt h) : Mask := fun i =>
  (if h = 0 then rootMask else laterMask) (((List.ofFn a).map Fin.val)[i]?.getD 0)

theorem masks_early {h : ℕ} (hh : h < 4) (a : Attempt h) :
    masks a = some (candidate h a) := by
  have hc : drawCount h = (level h).blocks := by
    unfold drawCount
    split <;> omega
  have hn : (level h).blocks ≤ ((List.ofFn a).map Fin.val).length := by simp [hc]
  simp only [masks, hh, hn, ↓reduceIte]
  rfl

theorem candidate_val {h : ℕ} (a : Attempt h) (r : Fin (drawCount h)) :
    candidate h a r.val =
      (if h = 0 then rootMask else laterMask) (a r).val := by
  simp [candidate, r.isLt]

theorem early_admission {h : ℕ} (hh : h < 4) (x : Vector) (good : Attempt h → Prop)
    (hg : ∀ a, good a → admits h (response (level h) x (candidate h a))) :
    1 - AkitaOffset.uPr (Attempt h) (fun a => ¬ good a) ≤ admission h x := by
  have price : AkitaOffset.uPr (Attempt h) (fun a => ¬ good a) =
      mean fun a => if ¬good a then (1 : ℝ) else 0 := by
    rw [EarlyRows.uPr_eq]
    unfold mean
    rw [← mul_sum, ← sum_filter]
    simp [div_eq_mul_inv, mul_comm]
    congr 1
    ext
    simp
  rw [price, ← mean_const (α := Attempt h) 1, ← mean_sub]
  apply mean_mono
  intro a
  rw [trial, masks_early hh]
  by_cases ha : good a
  · simp [ha, hg a ha]
  · simp [ha]
    split_ifs <;> simp [mean_const]

end AkitaOriginal.Stock
