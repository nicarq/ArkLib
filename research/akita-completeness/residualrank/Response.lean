import Mathlib

namespace AkitaResponse

theorem pooled_proposal (n : ℕ) {s a q t cost : ℝ}
    (hs : 0 ≤ s) (hq : 0 ≤ q) (hq1 : q ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a ≤ s*t) (price : s*q ≤ cost) :
    (s-a)*max 0 (q^n-t^n) ≤ min (s-a) (max 0 (cost-a)) := by
  have gap : 0 ≤ s-a := by nlinarith
  refine le_min ?_ ?_
  · apply mul_le_of_le_one_right gap
    exact max_le zero_le_one ((sub_le_self _ (by positivity)).trans (pow_le_one₀ hq hq1))
  rcases le_total q t with lo|hi
  · rw [max_eq_left (sub_nonpos.mpr (pow_le_pow_left₀ hq lo n)),mul_zero]
    exact le_max_left _ _
  rw [max_eq_right (sub_nonneg.mpr (pow_le_pow_left₀ ht hi n))]
  refine le_trans (b := s*q-a) ?_ ((sub_le_sub price (le_refl a)).trans (le_max_right _ _))
  have nonneg : a ≤ s*q := ha.trans (mul_le_mul_of_nonneg_left hi hs)
  induction n with
  | zero => simpa using sub_nonneg.mpr nonneg
  | succ n ih =>
    rw [pow_succ, pow_succ]
    linarith only [mul_le_mul_of_nonneg_left ih ht,
      mul_le_mul_of_nonneg_left (pow_le_one₀ hq hq1 (n := n))
        (mul_nonneg gap (sub_nonneg.mpr hi)),
      mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr ha)]

theorem cutoff {s a v m g x : ℝ} (ha : 0 < a) (hg : 0 < g) (hs : 0 < s)
    (gap : g = s-a*m) (budget : v ≤ m+g*x/a)
    (small : x ≤ 99/100) : a*v ≤ s*(1-g/(100*s)) := by
  have h := mul_le_mul_of_nonneg_left budget ha.le
  rw [mul_add, mul_div_cancel₀ _ ha.ne'] at h
  have eq : s*(1-g/(100*s)) = s-g/100 := by field_simp
  rw [eq]
  linarith only [gap,h,mul_le_mul_of_nonneg_left small hg.le]

noncomputable def base (p c x : ℝ) := p+c*(x+4/3*x^2)
noncomputable def cubic (x : ℝ) := (x+19/200)*(x-1/10)*(x-43/200)
noncomputable def bump (x : ℝ) := 9/5*(cubic x)^2
noncomputable def tangent (s x : ℝ) :=
  bump s + 18/5*cubic s*(3*(s-43/200)^2+17/20*(s-43/200)+713/20000)*(x-s)

theorem high_price {x : ℝ} (hi : 99/100 ≤ x) : 1 ≤ tangent (99/100) x := by
  norm_num [tangent,bump,cubic]
  linarith

theorem middle_price {p c x : ℝ} (hp : 36/10000 ≤ p) (hc : 0 ≤ c)
    (cap : c ≤ 62/10000) (lo : 4/5 ≤ x) (hi : x ≤ 1) :
    (5*x-4)*(1-p)+c*(4*x-4*x^2/3) ≤ tangent (15/16) x := by
  have poly : 4*x-4*x^2/3 ≤ 8/3 := by nlinarith [sq_nonneg (x-1)]
  have h : (5*x-4)*(1-36/10000)+(62/10000)*(8/3) ≤ tangent (15/16) x := by
    norm_num [tangent,bump,cubic]
    linarith
  linarith only [h,cap,mul_le_mul_of_nonneg_left poly hc,
    mul_le_mul_of_nonneg_left hp (show 0 ≤ 5*x-4 by linarith)]

theorem low_reserve {p c x charge : ℝ} (hc : 0 ≤ c) (lo : x ≤ 4/5)
    (support : ∀ s : ℝ, 43/200 ≤ s → s ≤ 99/100 → base p c x + tangent s x ≤ charge)
    (reserve : c*x^2*(4*x-1)/3 ≤ (1-x)*bump x) :
    c*x ≤ (1-x)*(charge-p) := by
  have pos : 0 ≤ 1-x := by linarith
  rcases le_total x (43/200) with h|h
  · have lower := support (43/200) le_rfl (by norm_num)
    norm_num [base,tangent,bump,cubic] at lower
    linarith only [mul_le_mul_of_nonneg_left lower pos,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc (sq_nonneg x))
        (show 4*x-1 ≤ 0 by linarith)]
  have lower := support x h (by linarith)
  simp only [tangent,sub_self,mul_zero,add_zero,base] at lower
  linarith only [reserve,mul_le_mul_of_nonneg_left lower pos]

theorem response_low {p c x y u charge : ℝ} (lo : x ≤ 4/5)
    (reserve : c*x ≤ (1-x)*(charge-p)) (line : (1-x)*(y-p) ≤ c*x+u) :
    y ≤ charge+u/(1-x) := by
  have pos : 0 < 1-x := by linarith
  rw [← sub_le_iff_le_add',le_div_iff₀ pos]
  linarith only [reserve,line]

theorem response_five {p c x y u charge : ℝ} (hp : 36/10000 ≤ p) (hc : 0 ≤ c)
    (cap : c ≤ 62/10000) (hy : y ≤ 1) (hu : 0 ≤ u)
    (support : ∀ s : ℝ, 43/200 ≤ s → s ≤ 99/100 → base p c x + tangent s x ≤ charge)
    (reserve : x ≤ 4/5 → (1-x)*(charge-p) ≥ c*x)
    (line : x ≤ 99/100 → (1-x)*(y-p) ≤ c*x+u) :
    y ≤ charge+5*u := by
  rcases le_total x (4/5) with lo|lo
  · have h := line (by linarith)
    apply le_of_mul_le_mul_left _ (show 0 < 1-x by linarith)
    linarith only [h,reserve lo,mul_le_mul_of_nonneg_right lo hu]
  rcases le_total x (99/100) with hi|hi
  · have h := support (15/16) (by norm_num) (by norm_num)
    unfold base at h
    linarith only [h,line hi, middle_price hp hc cap lo (by linarith),
      mul_le_mul_of_nonneg_left hy (show 0 ≤ 5*x-4 by linarith)]
  have h := support (99/100) (by norm_num) le_rfl
  unfold base at h
  linarith only [h,hy,hu,hp,high_price hi,
    mul_nonneg hc (show 0 ≤ x+4/3*x^2 by nlinarith [sq_nonneg x])]

theorem marked_chord {p s a q x b g : ℝ}
    (mass : b+g*(1-q) ≤ 1) (rejection : (s-a)*b ≤ p)
    (hs : 0 ≤ s-a) (hp : s*q-a ≤ p)
    (hx : 0 ≤ x) (cap : x ≤ 1-q) :
    (s-a)*(b+g*x) ≤ p+s*x := by
  rcases eq_or_lt_of_le (hx.trans cap) with h|h
  · have hzero : x = 0 := by linarith
    simpa [hzero] using rejection
  apply le_of_mul_le_mul_left _ h
  linarith only [mul_le_mul_of_nonneg_right rejection (sub_nonneg.mpr cap),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mass hs) hx,
    mul_le_mul_of_nonneg_right hp hx]

theorem marked_proposal (n : ℕ) {s a q t cost x : ℝ}
    (hs : 0 ≤ s) (hq : 0 ≤ q) (hq1 : q ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a ≤ s*t) (price : s*q ≤ cost) (hx : 0 ≤ x) (cap : x ≤ 1-q) :
    (s-a)*max 0 (q^n+(∑ i ∈ Finset.range n, q^i)*x-t^n) ≤
      min (s-a) (max 0 (cost-a))+s*x := by
  have h1 := mul_le_of_le_one_right hs ht1
  have pos : 0 ≤ s-a := sub_nonneg.mpr (ha.trans h1)
  have h2 : s*q-a ≤ min (s-a) (max 0 (cost-a)) := le_min
    (sub_le_sub (mul_le_of_le_one_right hs hq1) le_rfl)
    ((sub_le_sub price le_rfl).trans (le_max_right _ _))
  have mass : max 0 (q^n-t^n)+(∑ i ∈ Finset.range n, q^i)*(1-q) ≤ 1 := by
    have H : max 0 (q^n-t^n) ≤ q^n :=
      max_le (by positivity) (sub_le_self _ (by positivity))
    linarith only [H,geom_sum_mul q n]
  have upper := marked_chord mass (pooled_proposal n hs hq hq1 ht ht1 ha price)
    pos h2 hx cap
  refine le_trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) pos) upper
  · exact add_nonneg (le_max_left _ _) (mul_nonneg (by positivity) hx)
  · linarith only [le_max_right (0 : ℝ) (q^n-t^n)]

end AkitaResponse
