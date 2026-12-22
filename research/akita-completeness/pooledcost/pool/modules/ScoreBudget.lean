import Pool.PointRetry

namespace PooledCost.ScoreBudget

open Finset

theorem conditional {ι : Type} (s : Finset ι) (m q v : ι → ℝ) (x p : ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hle : ∀ i ∈ s, v i ≤ (q i)^4096)
    (mass : ∑ i ∈ s, m i ≤ 1)
    (hp : 0 < p) (paid : ∑ i ∈ s, m i * v i = p)
    (upper : 3397*(∑ i ∈ s, m i * (v i*q i)) ≤ p*(x-3397*(117655/4194304)*Real.log p)) :
    p ≤ Real.exp ((x-3397)/(403152563/4194304)) := by
  let r := Real.exp (Real.log p / 4096)
  have root : r^4096 = p := by
    unfold r
    rw [← Real.exp_nat_mul]
    norm_num
    rw [show 4096 * (Real.log p / 4096) = Real.log p by ring, Real.exp_log hp]
  have lower := RetryEntropy.weightedRetry s m q v 4096 (by decide)
    hm hq hv hle mass r (Real.exp_pos _).le (by rw [root,paid])
  rw [paid] at lower
  exact PointRetry.inverse p _ x r hp (Real.exp_pos _) root lower upper

theorem capped {x hi cost z a : ℝ} (free : 0 ≤ a) (hc : 0 < cost)
    (hp : 0 ≤ hi) (h₀ : x ≤ 1) (h₁ : x ≤ a+(z+hi)/cost) :
    x ≤ a+(min cost z + hi)/cost := by
  by_cases h : z ≤ cost
  · rwa [min_eq_right h]
  rw [min_eq_left (le_of_not_ge h)]
  have h' := (one_le_div hc).mpr (le_add_of_nonneg_right hp)
  linarith only [h₀,h',free]

theorem low (p v hi z : ℝ)
    (total : p ≤ 205/10^12+(1000421/995000)*(1/2^39+v))
    (raw : v ≤ 756456/10^12+(z+2760*hi)/2365320)
    (high : hi ≤ 750000*(306831/10^7)^4)
    (excess : z ≤ 7573512832/10^6) :
    p ≤ 4/1000 := by
  linarith only [total,raw,high,excess]

theorem all (p v z : ℝ)
    (total : p ≤ 205/10^12+(1000421/995000)*(1/2^39+v))
    (raw : v ≤ 756456/10^12+z/2393209)
    (excess : z ≤ 9519152644/10^6) :
    p ≤ 4/1000 := by
  linarith only [total,raw,excess]

theorem endpoints (p p' v v' hi : ℝ)
    (total : p ≤ 205/10^12+(1000421/995000)*(1/2^39+v))
    (total' : p' ≤ 205/10^12+(1000421/995000)*(1/2^39+v'))
    (raw : v ≤ 2800026242/10^12 + (1-2800026242/10^12)*hi/565)
    (raw' : v' ≤ 3946988927/10^12)
    (high : hi ≤ 750000*(306831/10^7)^4) :
    p ≤ 3994927763/10^12 ∧ p' ≤ 3968493282/10^12 := by
  constructor
  · linarith only [total,raw,high]
  · linarith only [total',raw']

end PooledCost.ScoreBudget
