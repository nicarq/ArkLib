import ShellPacking

open AkitaFilter Finset

namespace AkitaOriginal.Stock.Incidence
noncomputable section

def InRing (z : ℂ) : Prop := innerRadius ≤ ‖z‖ ∧ ‖z‖ ≤ 13

def InBoth (x y w : ℂ) : Prop := InRing (w + x) ∧ InRing (w + y)

def sliceRate (δ : ℝ) := 0.000000000033 / (δ - 0.000000000002)

private theorem squared (z : ℂ) (hz : InRing z) :
    169 - 0.0000000000325 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 169 := by
  obtain ⟨ha, hb⟩ := hz
  unfold innerRadius at ha
  constructor
  · have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13 - 351 / 2 ^ 48) ha 2
    linarith
  · linarith [pow_le_pow_left₀ (norm_nonneg _) hb 2]

private def Frame (d u v : ℝ) : Prop :=
  |u| ≤ 0.00000000001625 / d ∧
  169 - d ^ 2 / 4 - 0.00000000004 ≤ v ^ 2 ∧ v ^ 2 ≤ 169 - d ^ 2 / 4 ∧ 12.3 ≤ |v|

private theorem frame_bounds {d u v : ℝ} (hd : 0.000007 ≤ d) (hu : d ≤ 8)
    (h₁ : 169 - 0.0000000000325 ≤ (u + d/2) ^ 2 + v ^ 2 ∧ (u + d/2) ^ 2 + v ^ 2 ≤ 169)
    (h₂ : 169 - 0.0000000000325 ≤ (u - d/2) ^ 2 + v ^ 2 ∧ (u - d/2) ^ 2 + v ^ 2 ≤ 169) :
    Frame d u v := by
  have hpos : 0 < d := by linarith
  have hx : |u| ≤ 0.00000000001625 / d := by
    rw [abs_le, neg_le, le_div_iff₀ hpos, le_div_iff₀ hpos]
    constructor <;> linarith
  have hx' : |u| ≤ 0.0000024 := hx.trans ((div_le_iff₀ hpos).mpr (by linarith))
  have hs : u ^ 2 ≤ 0.0000024 ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx' 2
  have hl : 169 - d ^ 2 / 4 - 0.00000000004 ≤ v ^ 2 := by linarith
  refine ⟨hx, hl, by linarith [sq_nonneg u], ?_⟩
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  linarith [pow_le_pow_left₀ hpos.le hu 2]

private theorem height_gap {d u v u' v' : ℝ}
    (h : Frame d u v) (h' : Frame d u' v') (hs : 0 ≤ v ↔ 0 ≤ v') :
    |v - v'| < 0.000000000002 := by
  have hdiff : |v ^ 2 - v' ^ 2| ≤ 0.00000000004 := by
    rw [abs_le]
    constructor <;> linarith [h.2.1, h.2.2.1, h'.2.1, h'.2.2.1]
  have hsum : 24.6 ≤ |v + v'| := by
    have ha := h.2.2.2
    have hb := h'.2.2.2
    rcases le_or_gt 0 v with hv | hv
    · have hv' := hs.mp hv
      rw [abs_of_nonneg hv] at ha
      rw [abs_of_nonneg hv'] at hb
      rw [abs_of_nonneg (add_nonneg hv hv')]
      linarith
    · have hv' : v' < 0 := lt_of_not_ge (mt hs.mpr hv.not_ge)
      rw [abs_of_neg hv] at ha
      rw [abs_of_neg hv'] at hb
      rw [abs_of_neg (add_neg hv hv')]
      linarith
  rw [sq_sub_sq, abs_mul] at hdiff
  linarith [mul_le_mul_of_nonneg_right hsum (abs_nonneg (v - v'))]

private theorem frame_both {x y w r : ℂ} {d : ℝ} (hd : 0.000007 ≤ d) (hu : d ≤ 8)
    (hr : ‖r‖ = 1) (he : r * (x-y) = d) (hw : InBoth x y w) :
    Frame d ((r * (w+x)).re - d/2) (r * (w+x)).im := by
  have h₁ := squared _ hw.1
  have h₂ := squared _ hw.2
  have hnorm (z : ℂ) : ‖z‖ ^ 2 = (r*z).re ^ 2 + (r*z).im ^ 2 := by
    rw [sq, sq (r*z).re, sq (r*z).im, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
      norm_mul, hr, one_mul, sq]
  rw [hnorm] at h₁ h₂
  have hh : r * (w+y) = r * (w+x) - d := by rw [← he]; ring
  rw [hh, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h₂
  refine frame_bounds hd hu ?_ ?_
  · simpa only [sub_add_cancel] using h₁
  · rw [show (r*(w+x)).re - d/2 - d/2 = (r*(w+x)).re - d by ring]
    exact h₂

private theorem bins {d δ : ℝ} (hd : 0 < d) (hδ : 0.000000000002 < δ) :
    ∃ (n : ℕ) (k : ℝ → ℕ), (n : ℝ) ≤ 1 + sliceRate δ / d ∧
      (∀ u, |u| ≤ 0.00000000001625 / d → k u < n) ∧
      ∀ u v, |u| ≤ 0.00000000001625 / d → |v| ≤ 0.00000000001625 / d →
        k u = k v → |u - v| < δ - 0.000000000002 := by
  let b := 0.00000000001625 / d
  let s := δ - 0.000000000002
  have hs : 0 < s := sub_pos.mpr hδ
  have hb : 0 < b := by unfold b; positivity
  let k := fun u => ⌊(u+b)/s⌋₊
  refine ⟨⌊2*b/s⌋₊ + 1, k, ?_, ?_, ?_⟩
  · have hx : 2*b/s ≤ sliceRate δ / d := by
      unfold sliceRate b s
      rw [← mul_div_assoc, div_right_comm]
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) hs.le) hd.le
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 2*b/s by positivity)]
  · intro u hu
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    change |u| ≤ b at hu
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hu).2]) hs.le
  · intro u v hu hv he
    have h (x : ℝ) (hx : |x| ≤ b) : k x * s ≤ x + b ∧ x + b < (k x + 1 : ℝ) * s := by
      exact ⟨(le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg (by linarith [(abs_le.mp hx).1]) hs.le)),
        (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)⟩
    have h₁ := h u hu
    have h₂ := h v hv
    rw [he] at h₁
    change |u - v| < s
    rw [abs_lt]
    constructor <;> linarith

theorem cover {x y : ℂ} {δ : ℝ} (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4)
    (hd : 0.000007 ≤ ‖x-y‖) (hδ : 0.000000000002 < δ) :
    ∃ (n : ℕ) (cell : ℂ → ℕ) (side : ℂ → Bool),
      (n : ℝ) ≤ 1 + sliceRate δ / ‖x-y‖ ∧
      (∀ w, InBoth x y w → cell w < n) ∧
      (∀ w, InBoth x y w → side w = true → 12.3 ≤ ‖w‖) ∧
      ∀ w w', InBoth x y w → InBoth x y w' → cell w = cell w' → side w = side w' →
        ‖w-w'‖ < δ := by
  let d := ‖x-y‖
  have hp : 0 < d := by linarith
  have hu : d ≤ 8 := (norm_sub_le _ _).trans (by linarith)
  let r : ℂ := d / (x-y)
  have he : r * (x-y) = d := div_mul_cancel₀ _ (norm_pos_iff.mp hp)
  have hr : ‖r‖ = 1 := by
    unfold r
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    exact div_self hp.ne'
  let u := fun w => (r*(w+x)).re - d/2
  let v := fun w => (r*(w+x)).im
  have hf (w) (hw : InBoth x y w) : Frame d (u w) (v w) := frame_both hd hu hr he hw
  obtain ⟨n, k, hn, hk, hs⟩ := bins hp hδ
  let side := fun w => decide (0 ≤ v w) == decide ((r*x).im ≤ 0)
  refine ⟨n, k ∘ u, side, hn, fun w hw => hk _ (hf w hw).1, ?_, ?_⟩
  · intro w hw hside
    have hv := (hf w hw).2.2.2
    have hnorm := Complex.abs_im_le_norm (r*w)
    rw [norm_mul, hr, one_mul] at hnorm
    have hsign : 0 ≤ v w ↔ (r*x).im ≤ 0 := by simpa [side] using hside
    have heq : v w = (r*w).im + (r*x).im := by simp [v, mul_add]
    rcases le_or_gt 0 (v w) with hvw | hvw
    · rw [abs_of_nonneg hvw] at hv
      linarith [hsign.mp hvw, le_abs_self (r*w).im]
    · rw [abs_of_neg hvw] at hv
      linarith [lt_of_not_ge (mt hsign.mpr hvw.not_ge), neg_le_abs (r*w).im]
  · intro w w' hw hw' hcell hside
    have hv : 0 ≤ v w ↔ 0 ≤ v w' := by
      by_cases h : (r*x).im ≤ 0 <;> simpa [side, h] using hside
    have hi := height_gap (hf w hw) (hf w' hw') hv
    have hj := hs _ _ (hf w hw).1 (hf w' hw').1 hcell
    have hdist : ‖w-w'‖ ≤ |u w - u w'| + |v w - v w'| := by
      have h := Complex.norm_le_abs_re_add_abs_im (r*(w+x) - r*(w'+x))
      rw [← mul_sub, add_sub_add_right_eq_sub, norm_mul, hr, one_mul] at h
      unfold u v
      rw [sub_sub_sub_cancel_right, ← Complex.sub_re, ← Complex.sub_im, ← mul_sub,
        add_sub_add_right_eq_sub]
      exact h
    linarith

def kernelWeight (w : ℂ) : ℝ := 6 * 27 ^ 3 / ‖w‖ ^ 6

def radialWeight (r : ℝ) : ℝ := 6 * 27 ^ 3 * (1 / (12.9999 - r) ^ 6 + 1 / 12.3 ^ 6)

private theorem side_sum {y e n : ℕ} {δ : ℝ} {c : ℝ}
    {S : Finset (Fin 32 → ℤ)} (w : (Fin 32 → ℤ) → ℂ)
    (he : Even e) (he2 : 2 < e) (hy : 2 * y < e)
    (hδ : δ ^ 2 * (16 * (e - 2 : ℝ) / 15) ^ 15 ≤ 1)
    (hs : ∀ a ∈ S, IsShell y a)
    (hi : ∀ a ∈ S, ∀ b ∈ S, ‖eval a (oddRoot 32 0) - eval b (oddRoot 32 0)‖ = ‖w a - w b‖)
    (k : ℂ → ℕ) (hk : ∀ a ∈ S, k (w a) < n)
    (hf : ∀ a ∈ S, ∀ b ∈ S, k (w a) = k (w b) → ‖w a - w b‖ < δ)
    (hc : 0 < c) (hw : ∀ a ∈ S, c ≤ ‖w a‖) :
    ∑ a ∈ S, kernelWeight (w a) ≤ n * ((e / (e - 2 * y) : ℕ) : ℝ) * (6 * 27 ^ 3 / c ^ 6) := by
  have hm : ∀ a ∈ S, k (w a) ∈ range n := fun a ha => mem_range.mpr (hk a ha)
  rw [← sum_fiberwise_of_maps_to hm, mul_assoc]
  refine (sum_le_card_nsmul (range n) _ (((e / (e - 2*y) : ℕ) : ℝ) * (6 * 27 ^ 3 / c ^ 6)) ?_).trans (le_of_eq ?_)
  · intro j _
    let T := S.filter (fun a => k (w a) = j)
    have ht : T ⊆ S := filter_subset _ _
    have hcard := packed_card T (fun a ha => hs a (ht ha)) he he2 hy hδ (by
      intro a ha b hb
      rw [hi a (ht ha) b (ht hb)]
      exact hf _ (ht ha) _ (ht hb) ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
    have hpoint (a) (ha : a ∈ T) : kernelWeight (w a) ≤ 6 * 27 ^ 3 / c ^ 6 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hc.le (hw _ (ht ha)) 6)
    refine (sum_le_card_nsmul T _ _ hpoint).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
  · rw [nsmul_eq_mul, card_range]

theorem pair_charge {y e : ℕ} {δ : ℝ} {x x' : ℂ}
    (hx : ‖x‖ ≤ 4) (hx' : ‖x'‖ ≤ 4) (hd : 0.000007 ≤ ‖x-x'‖)
    (he : Even e) (he2 : 2 < e) (hy : 2 * y < e) (hp : 0.000000000002 < δ)
    (hδ : δ ^ 2 * (16 * (e - 2 : ℝ) / 15) ^ 15 ≤ 1)
    {S : Finset (Fin 32 → ℤ)} (w : (Fin 32 → ℤ) → ℂ)
    (hs : ∀ a ∈ S, IsShell y a)
    (hi : ∀ a ∈ S, ∀ b ∈ S, ‖eval a (oddRoot 32 0) - eval b (oddRoot 32 0)‖ = ‖w a - w b‖)
    (hw : ∀ a ∈ S, InBoth x x' (w a)) :
    ∑ a ∈ S, kernelWeight (w a) ≤
      (1 + sliceRate δ / ‖x-x'‖) * ((e / (e - 2*y) : ℕ) : ℝ) *
        min (radialWeight ‖x‖) (radialWeight ‖x'‖) := by
  obtain ⟨n, k, side, hn, hk, hfar, hclose⟩ := cover hx hx' hd hp
  have h0 {T : Finset (Fin 32 → ℤ)} (ht : T ⊆ S)
      (hb : ∀ a ∈ T, ∀ b ∈ T, side (w a) = side (w b))
      {c : ℝ} (hc : 0 < c) (hl : ∀ a ∈ T, c ≤ ‖w a‖) :
      ∑ a ∈ T, kernelWeight (w a) ≤
        (1 + sliceRate δ / ‖x-x'‖) * ((e / (e - 2*y) : ℕ) : ℝ) * (6 * 27 ^ 3 / c ^ 6) := by
    refine (side_sum w he he2 hy hδ (fun a ha => hs a (ht ha))
      (fun a ha b hb => hi a (ht ha) b (ht hb)) k (fun a ha => hk _ (hw _ (ht ha)))
      (fun a ha b hb' heq => hclose _ _ (hw _ (ht ha)) (hw _ (ht hb')) heq (hb a ha b hb'))
      hc hl).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity)
  have h1 (z : ℂ) (hz : ‖z‖ ≤ 4) (hh : ∀ a ∈ S, InRing (w a + z)) :
      ∑ a ∈ S, kernelWeight (w a) ≤
        (1 + sliceRate δ / ‖x-x'‖) * ((e / (e - 2*y) : ℕ) : ℝ) * radialWeight ‖z‖ := by
    rw [← sum_filter_add_sum_filter_not S (fun a => side (w a) = true)]
    refine (add_le_add (h0 (filter_subset _ _) ?_ (by norm_num : (0 : ℝ) < 12.3) ?_)
      (h0 (filter_subset _ _) ?_ (by linarith : 0 < 12.9999 - ‖z‖) ?_)).trans (le_of_eq ?_)
    · exact fun _ ha _ hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    · exact fun a ha => hfar _ (hw a (mem_filter.mp ha).1) (mem_filter.mp ha).2
    · intro a ha b hb
      simp [(mem_filter.mp ha).2, (mem_filter.mp hb).2]
    · intro a ha
      have hl := (hh a (mem_filter.mp ha).1).1
      unfold innerRadius at hl
      linarith [norm_add_le (w a) z]
    · unfold radialWeight
      ring
  rw [mul_min_of_nonneg _ _ (by
    unfold sliceRate
    have : 0 < δ - 0.000000000002 := by linarith
    positivity)]
  exact le_min (h1 x hx (fun a ha => (hw a ha).1)) (h1 x' hx' (fun a ha => (hw a ha).2))

end
end AkitaOriginal.Stock.Incidence
