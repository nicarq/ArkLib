import EarlyRoot
import EarlyPack
import EarlyTail

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock

open AkitaOffset.C1 (S1 S2 InRange z1 ok1 mask31 cells2 embed negMul)

private def byte {x : Vector} {a : ℕ} (hx : DigitSource a x) (i : ℕ) : Fin (2 * a) :=
  ⟨(x i + a).toNat, by have := hx i; omega⟩

private theorem byte_val {x : Vector} {a : ℕ} (hx : DigitSource a x) (i : ℕ) :
    ((byte hx i).val : ℤ) - (a : ℤ) = x i := by
  simp only [byte]
  have := hx i
  omega

private def firstSource {x : Vector} (hx : DigitSource 4 x) : S1 :=
  fun r p j => byte hx (r.val * 256 * 2048 + (p.val * 2048 + j.val))

private def secondSource {x : Vector} (hx : DigitSource 8 x) : S2 :=
  fun r p j => byte hx ((r.val * 1024 + p.val) * 128 + j.val)

private theorem second_cells {x : Vector} (hx : DigitSource 8 x) (r : Fin 30) (p : Fin 1024) :
    cells2 (secondSource hx) (r.val * 1024 + p.val) = fun j => x ((r.val * 1024 + p.val) * 128 + j.val) := by
  funext j
  have hp := p.isLt
  have hr := r.isLt
  have h : r.val * 1024 + p.val < 30 * 1024 := by omega
  have hd : (r.val * 1024 + p.val) / 1024 = r.val := by omega
  have hm : (r.val * 1024 + p.val) % 1024 = p.val := by omega
  simp only [cells2, h, ↓reduceDIte, secondSource, hd, hm]
  exact byte_val hx _

theorem first_response {x : Vector} (hx : DigitSource 4 x) (a : Attempt 1) :
    coefficient one x (candidate 1 a) = z1 (firstSource hx) a := by
  funext p k
  rw [coefficient_eq]
  unfold z1
  refine sum_congr rfl fun r _ => ?_
  have hm : (fun i : Fin 2048 => expanded one (candidate 1 a) r.val i.val) =
      embed 128 16 2048 (mask31 (a r).val) := by
    funext i
    have hi : i.val / 16 < 128 := by omega
    have hc : candidate 1 a r.val = laterMask (a r).val := by
      simpa only [show 1 ≠ 0 by decide, ↓reduceIte] using candidate_val a r
    simp only [expanded, hc, embed, hi, and_true]
    change (if i.val % 16 = 0 then laterMask (a r).val (i.val / 16) else 0) = _
    split
    · exact laterMask_eq _ (a r).isLt ⟨_, hi⟩
    · rfl
  refine congrArg₂ (fun c s => negMul c s k) hm ?_
  funext j
  exact (byte_val hx _).symm

theorem second_response {x : Vector} (hx : DigitSource 8 x) (a : Attempt 2) :
    coefficient two (pack x) (candidate 2 a) = rawSecond (secondSource hx) a := by
  funext p k
  rw [coefficient_eq]
  unfold rawSecond AkitaOffset.C1.foldZ
  refine sum_congr rfl fun r _ => ?_
  have hm : (fun i : Fin 128 => expanded two (candidate 2 a) r.val i.val) = mask31 (a r).val := by
    funext i
    have hc : candidate 2 a r.val = laterMask (a r).val := by
      simpa only [show 2 ≠ 0 by decide, ↓reduceIte] using candidate_val a r
    simp only [expanded, hc]
    have hdiv : two.degree / two.carrier = 1 := by decide
    simp only [hdiv, Nat.mod_one, Nat.div_one, ↓reduceIte]
    exact laterMask_eq _ (a r).isLt i
  refine congrArg₂ (fun c s => negMul c s k) hm ?_
  erw [second_cells hx r p]
  funext j
  refine Eq.trans ?_ (pack_grid x (r.val * 1024 + p.val) j).symm
  apply congrArg (pack x)
  change r.val * 1024 * 128 + (p.val * 128 + j.val) = (r.val * 1024 + p.val) * 128 + j.val
  ring

theorem first_admission {x : Vector} (hx : DigitSource 4 x) :
    1 - 0.000000001500 ≤ admission 1 x := by
  refine (sub_le_sub_left (EarlyRows.row1 (firstSource hx)) 1).trans ?_
  apply early_admission (h := 1) (by decide) x (fun a => ok1 (firstSource hx) a)
  intro a ha
  apply inRange_grid (s := one)
  rw [first_response hx]
  exact ha

theorem second_admission {x : Vector} (hx : DigitSource 8 x) :
    1 - 47198061 / 10 ^ 10 ≤ admission 2 (pack x) := by
  refine (sub_le_sub_left (second_failure (secondSource hx)) 1).trans ?_
  apply early_admission (h := 2) (by decide) (pack x)
    (fun a => InRange (-2184) 1911 (rawSecond (secondSource hx) a))
  intro a ha
  apply inRange_grid (s := two)
  rw [second_response hx]
  exact ha

end AkitaOriginal.Stock
