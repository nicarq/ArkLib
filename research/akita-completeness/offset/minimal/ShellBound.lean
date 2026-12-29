import ShellChecks

open Finset AkitaFilter

namespace ShellBound

theorem nonnegative (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 961) : pev neg x ≤ pev pos x := by
  refine pev_le_of_checkCover' (D := 10000) (by decide) lengths.1 points cover
    0 9610000 (by decide +kernel) (by decide +kernel) ?_ ?_
  · push_cast
    positivity
  · push_cast
    linarith

theorem majorizes (x : ℝ) (h0 : innerRadius ^ 2 ≤ x) (h1 : x ≤ 961) :
    pev neg x + den ≤ pev pos x := by
  rw [← pev_addConst]
  refine pev_le_of_checkCover' (D := 10000) (by decide) lengths.2.1 high tail
    1689999 9610000 (by decide +kernel) (by decide +kernel) ?_ ?_
  · have h : (1689999 : ℝ) ≤ 10000 * innerRadius ^ 2 := by norm_num [innerRadius]
    push_cast
    exact h.trans (mul_le_mul_of_nonneg_left h0 (by norm_num))
  · push_cast
    linarith

theorem radial_spec {d : ℕ} [NeZero d] (hd : d = 128) (j : ℕ) (hj : j < radial.length) :
    momentSum d 31 j = ((radial[j] : ℕ) : ℝ) := by
  have hlen := lengths.2.2.2
  have h := momentSum_eq (d := d) es ps radial (Nat.factorial 120) 31 60
    (Nat.factorial_pos 120) (by omega) rowZero (hd ▸ powers) newton extraction j (by omega)
  rw [h, List.getD_eq_getElem radial 0 hj]

private theorem finish {d m X Y S P N : ℕ} (hm : 0 < m) (h1 : 2 * m * X + d * N ≤ d * P)
    (h2 : X + Y = S) (hnum : 20 * (d * P) ≤ 2 * m * (7 * S) + 20 * (d * N)) :
    13 * S ≤ 20 * Y := by
  have h3 : 2 * m * (20 * X) ≤ 2 * m * (7 * S) := by nlinarith
  have h4 : 20 * X ≤ 7 * S := Nat.le_of_mul_le_mul_left h3 (by omega)
  omega

theorem inner_mass {d : ℕ} [NeZero d] (hd : d = 128) :
    13 * #(shell d 31) ≤ 20 * #(innerSet d) := by
  have hn : 20 * (d * dotN pos radial) ≤
      2 * den * (7 * (Nat.choose d 31 * 2 ^ 31)) + 20 * (d * dotN neg radial) := by
    subst d
    exact integrated
  have hp := lengths.2.2.1
  obtain ⟨h1, h2⟩ := card_inner_ge (d := d) (e := 7) (by omega) (by decide) 31
    (show (0 : ℝ) ≤ innerRadius by norm_num [innerRadius]) pos neg radial den hp.le
    (lengths.1.trans hp).le
    (fun x h0 h1 => nonnegative x h0 (by norm_num at h1; exact h1))
    (fun x h0 h1 => majorizes x h0 (by norm_num at h1; exact h1)) (radial_spec hd)
  rw [card_shell] at h2 ⊢
  have hden : 0 < den := by decide +kernel
  have result := finish hden h1 h2 hn
  unfold innerSet
  exact result

#print axioms inner_mass

end ShellBound
