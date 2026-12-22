import Pool.ScoreBudget

namespace PooledCost.LogSegments

theorem price (p q x r t k g : ℝ)
    (hp : 0 < p) (hr : 0 < r) (ht : 0 ≤ t) (root : r^4096 = p)
    (lower : p*r ≤ q) (upper : t*q ≤ p*(x-g-k*Real.log p)) :
    t+g+(k+t/4096)*Real.log p ≤ x := by
  have payment : t*r ≤ x-g-k*Real.log p := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left lower ht, upper]
  have l : Real.log p = 4096 * Real.log r := by
    rw [← root, Real.log_pow]
    norm_num
  rw [l] at payment ⊢
  linarith only [payment, mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) ht]

theorem interval (a b p v k x r u : ℝ)
    (ha : 0 < a) (h : a < b) (hl : a ≤ p) (hu : p ≤ b) (hk : 0 ≤ k)
    (left : x+r*(a-u) ≤ v+k*Real.log a)
    (right : x+r*(b-u) ≤ v+k*Real.log b) :
    x+r*(p-u) ≤ v+k*Real.log p := by
  let s := (b-p)/(b-a)
  let t := (p-a)/(b-a)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h.le)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h.le)
  have norm : s+t=1 := by
    unfold s t
    rw [← add_div, show b-p+(p-a)=b-a by ring, div_self (sub_ne_zero.mpr h.ne')]
  have arg : s*a+t*b=p := by
    unfold s t
    field_simp
    ring
  have c := strictConcaveOn_log_Ioi.concaveOn.2
    (show a ∈ Set.Ioi (0:ℝ) from ha) (ha.trans h) hs ht norm
  simp only [smul_eq_mul, arg] at c
  have l := mul_le_mul_of_nonneg_left left hs
  have m := mul_le_mul_of_nonneg_left right ht
  have q := add_le_add l m
  rw [show s*(x+r*(a-u))+t*(x+r*(b-u)) = (s+t)*(x-r*u)+r*(s*a+t*b) by ring,
    show s*(v+k*Real.log a)+t*(v+k*Real.log b) =
      (s+t)*v+k*(s*Real.log a+t*Real.log b) by ring, arg, norm] at q
  linarith only [q,mul_le_mul_of_nonneg_left c hk]

theorem cutoff (p a h x b f m : ℝ)
    (hf : 0 < f) (hm : 0 < m) (hx : x ≤ b)
    (bound : b+(f/m)*(p-a) ≤ x+f*h) :
    p ≤ a+m*h := by
  have e : (f/m)*(p-a) ≤ f*h := by linarith only [bound,hx]
  rw [div_mul_eq_mul_div, div_le_iff₀ hm] at e
  apply le_of_mul_le_mul_left _ hf
  linarith only [e]

theorem square (p a x b h r d c : ℝ)
    (hr : 0 < r) (hd : 0 < d) (hh : 0 ≤ h) (hc : c ≤ r)
    (bound : b+d/(4*r)+r*(p-a) ≤ x+c*h) :
    p ≤ a+h+(max (x-b) 0)^2/d := by
  let u := max (x-b) 0
  have hu : x-b ≤ u := le_max_left _ _
  have step : u ≤ d/(4*r)+r*(u^2/d) := by
    have l : 0 ≤ (d-2*r*u)^2 := sq_nonneg _
    field_simp
    linarith only [l]
  apply le_of_mul_le_mul_left _ hr
  change r*p ≤ r*(a+h+u^2/d)
  linarith only [hu,step,bound,mul_le_mul_of_nonneg_right hc hh]

end PooledCost.LogSegments
