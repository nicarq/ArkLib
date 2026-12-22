import Pool.GridSupport
import Pool.ShiftedReserve
import Mathlib.Tactic.Linarith

namespace PooledCost.GridPolynomial

open GridSupport ImageReserve

def mainTerm (v : ℚ) : ℚ := baseline + rate*(v+v^2+v^3+2*v^4)

def rootTerm (v : ℚ) : ℚ := (v^2-1/100)*(v+3/10)*(v-7/20)

def amount (v : ℚ) : ℚ := mainTerm v + 2*(rootTerm v)^2

theorem main_nonneg (v : ℚ) : 0 ≤ mainTerm v := by
  have h : 2*rate/7 ≤ baseline := by
    norm_num [baseline, rate, scale, gamma, beta, alpha, gap]
  unfold mainTerm
  linarith only [h,mul_nonneg rate_positive.le (sq_nonneg (v+4/7)),
    mul_nonneg rate_positive.le (sq_nonneg (v^2+v/4))]

theorem middle (v : ℚ) (lo : 1/2 ≤ v) : v^4/50 ≤ 2*(rootTerm v)^2 := by
  have sq : 1/4 ≤ v^2 := by linarith only [lo,sq_nonneg (v-1/2)]
  have t : 24/25*v^2 ≤ v^2-1/100 := by linarith only [sq]
  have prod : 11/100*v^2 ≤ rootTerm v := by
    unfold rootTerm
    have g : (24/25*v^2)*(4/5) ≤ (v^2-1/100)*(v+3/10) :=
      mul_le_mul t (by linarith only [lo]) (by norm_num) (by linarith only [sq])
    have u : (24/25*v^2)*(4/5)*(3/20) ≤ (v^2-1/100)*(v+3/10)*(v-7/20) :=
      mul_le_mul g (by linarith only [lo]) (by norm_num) (by linarith only [sq,g])
    linarith only [u,sq]
  linarith only [pow_le_pow_left₀ (show 0 ≤ 11/100*v^2 by linarith only [sq]) prod 2,
    sq_nonneg (v^2)]

theorem reserve (v : ℚ) (hi : v ≤ 4/5) :
    rate*v ≤ (1-v)*(amount v-baseline) := by
  have hp : 0 ≤ 1-v := by linarith only [hi]
  unfold amount mainTerm
  rcases le_total v (1/2) with low | low
  · linarith only [mul_nonneg hp (sq_nonneg (rootTerm v)),
      mul_nonneg rate_positive.le (mul_nonneg (sq_nonneg (v^2))
        (show 0 ≤ 1-2*v by linarith only [low]))]
  have cap : rate ≤ 62/10000 := by
    norm_num [rate, scale, gamma, beta, alpha, gap]
  have gap' : rate*(2*v-1) ≤ (1-v)/50 := by
    linarith only [hi, mul_le_mul_of_nonneg_right cap (show 0 ≤ 2*v-1 by linarith only [low])]
  linarith only [mul_le_mul_of_nonneg_left (middle v low) hp,
    mul_le_mul_of_nonneg_left gap' (sq_nonneg (v^2))]

theorem high (v : ℚ) (lo : 4/5 ≤ v) :
    2*(647/250*v-4503/2500)^2 ≤ 2*(rootTerm v)^2 := by
  have h : 647/250*v-4503/2500 ≤ rootTerm v := by
    unfold rootTerm
    linarith only [mul_nonneg (sq_nonneg (v-9/10))
      (show 0 ≤ v^2+7/4*v+89/40 by linarith only [sq_nonneg v,lo])]
  linarith only [pow_le_pow_left₀ (show 0 ≤ 647/250*v-4503/2500 by linarith only [lo]) h 2]

theorem high_line (v u t : ℚ) (lo : 4/5 ≤ v)
    (disc : (-4*(647/250)*(4503/2500)-u)^2 ≤
      4*(2*(647/250)^2)*(2*(4503/2500)^2-t)) :
    u*v+t ≤ amount v := by
  have sq := ShiftedReserve.tail v (2*(4503/2500)^2-t)
    (-4*(647/250)*(4503/2500)-u) (2*(647/250)^2) (by norm_num) disc
  unfold amount
  linarith only [main_nonneg v,high v lo,sq]

theorem polynomial (v : ℚ) : Offers v (amount v) := by
  have ha : 0 ≤ amount v := add_nonneg (main_nonneg v)
    (mul_nonneg (by norm_num) (sq_nonneg _))
  refine ⟨ha,reserve v,?_,?_⟩
  · rcases le_total v (4/5) with small | large
    · exact low_rising v _ small (reserve v small)
    have h : 5*(1-baseline)+5*rate ≤ 5013/1000 := by
      norm_num [baseline, rate, scale, gamma, beta, alpha, gap]
    have k : 5*baseline-4 ≤ -7963/2000 := by
      norm_num [baseline, scale, gamma, beta, alpha, gap]
    unfold rising
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ v by linarith only [large]),
      k,high_line v (5013/1000) (-7963/2000) large (by norm_num)]
  · unfold upper
    rcases le_total v (4/5) with small | large
    · linarith only [ha,small]
    linarith only [high_line v (269/40) (1-269/40*(99/100)) large (by norm_num)]

end PooledCost.GridPolynomial
