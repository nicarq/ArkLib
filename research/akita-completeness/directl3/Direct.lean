import Mathlib

open Finset

namespace AkitaDirect

theorem dropDiagonal {x y : ℝ} (cap : x ≤ (1051/100)^2) (rest : x ≤ 1528/100 + y) :
    x ≤ min 282 (38+y) - 2272/100 := by
  rw [le_sub_iff_add_le]
  exact le_min (by linarith) (by linarith)

theorem newSecond {v s : ℝ} (old : v ≤ 31617)
    (drop : s ≤ v - 832*(2272/100)) : s ≤ 12714 := by linarith

theorem newFourth {l m : ℝ} (pairs : l ≤ 1/1000) (lo : 0 ≤ m) (hi : m ≤ 16) :
    (444/10)^2 * (3*416^2 + 3*832*l + m^2) ≤ 180^4 := by
  linarith only [pairs, pow_le_pow_left₀ lo hi 2]

theorem priceCharge {a b r y cap rate : ℝ} (rate0 : 0 ≤ rate)
    (weight : 0 ≤ y)
    (fee : b ≤ a + cap + rate * r) (fixed : 0 ≤ cap) (covered : r ≤ y) :
    max 0 (b-a) ≤ cap + rate * y := by
  exact max_le (by positivity) (by linarith [mul_le_mul_of_nonneg_left covered rate0])

theorem colExcess {ι : Type*} (s : Finset ι) (a v d : ι → ℝ) (n q u : ℝ)
    (n0 : 0 ≤ n) (price : n*q ≤ ∑ j ∈ s, v j)
    (fixed : n*u = ∑ j ∈ s, a j)
    (excess : ∀ j ∈ s, max 0 (v j-a j) ≤ d j) :
    n * max 0 (q-u) ≤ ∑ j ∈ s, d j := by
  rw [mul_max_of_nonneg _ _ n0, mul_zero, mul_sub, fixed]
  refine max_le (sum_nonneg fun j hj ↦ (le_max_left _ _).trans (excess j hj)) ?_
  refine (sub_le_sub price (le_refl _)).trans ?_
  rw [← sum_sub_distrib]
  exact sum_le_sum fun j hj ↦ (le_max_right _ _).trans (excess j hj)

theorem exhaustionChord (n : ℕ) (q a : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (1-a)*(q^n-a^n) ≤ max 0 (q-a) := by
  rcases le_total q a with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha1)
      (sub_nonpos.mpr (pow_le_pow_left₀ hq h n))).trans (le_max_left _ _)
  rw [max_eq_right (sub_nonneg.mpr h)]
  induction n with
  | zero => simp [h]
  | succ n ih =>
    have hpow := pow_le_one₀ hq h1 (n := n)
    rw [pow_succ, pow_succ]
    linarith only [mul_le_mul_of_nonneg_left ih ha,
      mul_le_mul_of_nonneg_left hpow (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr h))]

theorem thresholdCharge (q a t : ℝ) :
    (t-a)*(if t < q then 1 else 0) ≤ max 0 (q-a) := by
  split
  · exact (by linarith : (t-a)*1 ≤ q-a).trans (le_max_right _ _)
  · simp

theorem weightedCost {ι κ : Type*} (s : Finset ι) (cols : Finset κ)
    (p v : ι → ℝ) (d : ι → κ → ℝ) (cost : κ → ℝ) (n rate : ℝ)
    (positive : ∀ i ∈ s, 0 ≤ p i)
    (perDraw : ∀ i ∈ s, n * (rate * v i) ≤ ∑ j ∈ cols, d i j)
    (budget : ∀ j ∈ cols, ∑ i ∈ s, p i * d i j ≤ cost j) :
    n * (rate * ∑ i ∈ s, p i * v i) ≤ ∑ j ∈ cols, cost j := by
  calc
    _ = ∑ i ∈ s, p i * (n * (rate * v i)) := by
        simp only [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ i ∈ s, p i * ∑ j ∈ cols, d i j :=
        sum_le_sum fun i h ↦ mul_le_mul_of_nonneg_left (perDraw i h) (positive i h)
    _ = ∑ j ∈ cols, ∑ i ∈ s, p i * d i j := by
        simp only [mul_sum]
        exact sum_comm
    _ ≤ _ := sum_le_sum budget

theorem preselection {ι : Type*} (s : Finset ι) (p v y : ι → ℝ)
    (positive : ∀ i ∈ s, 0 ≤ p i) (subprob : ∑ i ∈ s, p i ≤ 1)
    {a r m : ℝ} (a0 : 0 ≤ a) (r0 : 0 ≤ r)
    (line : ∀ i ∈ s, v i ≤ a + r * y i)
    (moment : ∑ i ∈ s, p i * y i ≤ m) :
    ∑ i ∈ s, p i * v i ≤ a + r*m := by
  calc
    _ ≤ ∑ i ∈ s, p i * (a + r * y i) :=
        sum_le_sum fun i h ↦ mul_le_mul_of_nonneg_left (line i h) (positive i h)
    _ = (∑ i ∈ s, p i)*a + r*(∑ i ∈ s, p i * y i) := by
        simp only [mul_add, sum_add_distrib, sum_mul, mul_sum]
        congr 1
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right subprob a0,
      mul_le_mul_of_nonneg_left moment r0]

theorem scoreGate (p A B : ℝ) (price : p*(49/50-A) ≤ 19/5000*B)
    (total : A+B ≤ 49/50) (room : A < 49/50) : p ≤ 19/5000 := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr room)
  linarith

theorem meanAndSpread (u v A B : ℝ) (mean : u ≤ -15/100) (spread : v ≤ 4)
    (line : A+B ≤ 894/1000 + (78/1000)*(240/512) + 162/1000*u + 17/1000*v)
    (fixed : A ≤ 650/1000 + 100/1000*u + 135/10000*v) :
    A+B < 49/50 ∧ A < 7/10 := by constructor <;> linarith

theorem priceExcess (p A B : ℝ) (price : p*(49/50-A) ≤ 19/5000*B) (cap : p ≤ 1) :
    (p-19/5000)*(28/100) ≤
      19/5000*max 0 (A+B-49/50) + (1-19/5000)*max 0 (A-7/10) := by
  rcases le_total p (19/5000) with small | big
  · have l := le_max_left (0 : ℝ) (A+B-49/50)
    have r := le_max_left (0 : ℝ) (A-7/10)
    linarith
  · have h := (mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (A-7/10))
        (sub_nonneg.mpr big)).trans (mul_le_mul_of_nonneg_right
          (sub_le_sub cap (le_refl (19/5000))) (le_max_left _ _))
    linarith only [price, h, le_max_right (0:ℝ) (A+B-49/50)]

theorem excessBudget (p f : ℝ)
    (raw : (p-19/5000)*(28/100) ≤ 19/5000*(12/1000)+(1-19/5000)*(4/10^6))
    (selection : f ≤ 200/199*p + 1/10^12) :
    f < 4/1000 := by linarith

theorem marginalThreshold (p d : ℝ)
    (bound : (49/50-399/640)*p ≤ d) (moment : d ≤ 1419/10^6) :
    200/199*p + 1/10^12 < 4/1000 := by linarith

theorem marginalExhaustion (p d : ℝ)
    (bound : (1-399/640)*p ≤ d) (moment : d ≤ 1498/10^6) :
    200/199*p + 1/10^12 < 4/1000 := by linarith

theorem throughSelection {ι : Type*} (s : Finset ι) (mass draw loss debit : ι → ℝ)
    (r t : ℝ) (pos : 0 ≤ r) (t0 : 0 ≤ t) (cost0 : ∀ i ∈ s, 0 ≤ mass i)
    (total : ∑ i ∈ s, mass i ≤ 1)
    (raw : ∀ i ∈ s, r * draw i ≤ debit i)
    (first : ∀ i ∈ s, loss i ≤ 200/199*draw i + t) :
    r * (∑ i ∈ s, mass i * loss i) ≤
      200/199 * (∑ i ∈ s, mass i * debit i) + r*t := by
  calc
    _ ≤ ∑ i ∈ s, mass i * (r*t + 200/199*debit i) := by
        rw [mul_sum]
        apply sum_le_sum
        intro i hi
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (cost0 i hi)
        linarith only [mul_le_mul_of_nonneg_left (first i hi) pos, raw i hi]
    _ ≤ _ := by
        rw [add_comm]
        exact preselection s mass _ debit cost0 total (mul_nonneg pos t0) (by norm_num)
          (fun _ _ ↦ le_rfl) le_rfl

theorem fullBudget (loss debit tail rate : ℝ)
    (h : rate*loss ≤ 200/199*debit + rate*tail) (tiny : tail ≤ 1/10^12)
    (cases : (rate = 1-399/640 ∧ debit ≤ 1498/10^6) ∨
             (rate = 49/50-399/640 ∧ debit ≤ 1419/10^6)) :
    loss < 4/1000 := by
  rcases cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith

theorem absorbMoment {r w cap : ℝ} (weight : 0 ≤ w) (price : w ≤ cap) :
    w*r ≤ w + max 0 (r-1)*cap := by
  have h := (mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (r-1)) weight).trans
    (mul_le_mul_of_nonneg_left price (le_max_left _ _))
  linarith

theorem imageBudget (p K W D : ℝ) (p0 : 0 ≤ p) (d0 : 0 ≤ D)
    (price : (K - 3/5*W)*p ≤ 200/199*(37/25000)*(W+D)) :
    (K - 3/5*(W+D))*p ≤ 200/199*(37/25000)*(W+D) := by
  linarith only [price, mul_nonneg d0 p0]

theorem restrictedFloor (p c d l : ℝ) (gap : p < l) (hc : 0 ≤ c) :
    max l (p+c*(d+5/4*d^2)+5/4*d^6) ≤
      l + (5/4*c+c^2/(4*(l-p)))*d^2+5/4*d^6 := by
    have hp := sub_pos.mpr gap
    have term : c*d ≤ l-p + c^2/(4*(l-p))*d^2 := by
      rw [div_mul_eq_mul_div]
      apply sub_le_iff_le_add'.mp
      rw [le_div_iff₀ (by positivity : 0 < 4*(l-p))]
      linarith only [sq_nonneg (c*d-2*(l-p))]
    exact max_le (by
      have pos : 0 ≤ (5/4*c+c^2/(4*(l-p)))*d^2+5/4*d^6 := by positivity
      linarith only [pos]) (by linarith only [term])

theorem earlierRisk (failure outside : ℝ)
    (budget : failure ≤ outside + 3942/10^6)
    (remaining : outside ≤ 58/10^6) : failure ≤ 4/1000 := by linarith

theorem initialExcess {ι κ : Type*} (s : Finset ι) (cols : Finset κ)
    (mass q : ι → ℝ) (a : κ → ℝ) (v : ι → κ → ℝ) (d : κ → ℝ)
    (pos : ∀ i ∈ s, 0 ≤ mass i)
    (fixed : 512*(399/640 : ℝ) = ∑ j ∈ cols, a j)
    (fees : ∀ i ∈ s, 512*q i ≤ ∑ j ∈ cols, v i j)
    (prices : ∀ j ∈ cols, ∑ i ∈ s, mass i * max 0 (v i j-a j) ≤ d j) :
    512 * ∑ i ∈ s, mass i * max 0 (q i-399/640) ≤ ∑ j ∈ cols, d j := by
  have draw : ∀ i ∈ s, 512 * (1 * max 0 (q i-399/640)) ≤
      ∑ j ∈ cols, max 0 (v i j-a j) := by
    intro i hi
    rw [one_mul]
    exact colExcess cols a (v i) _ _ _ _ (by norm_num) (fees i hi) fixed (fun _ _ ↦ le_rfl)
  simpa only [one_mul] using
    weightedCost s cols mass _ _ d 512 1 pos draw prices

theorem initialBudget (loss raw bill : ℝ) (charge : 512*raw ≤ bill)
    (arithmetic :
      (bill ≤ 512*(1492/10^6) ∧
        (1-399/640)*(loss-1/10^12) ≤ 200/199*(251/250)*raw) ∨
      (bill ≤ 512*(1413/10^6) ∧
        (49/50-399/640)*(loss-1/10^12) ≤ 200/199*(251/250)*raw)) :
    loss < 4/1000 := by
  rcases arithmetic with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

theorem gateResidual (loss rate floor debit base : ℝ) (pos : 0 ≤ rate)
    (direct : Prop) [Decidable direct] (cert : direct → loss ≤ floor)
    (marginal : rate * loss ≤ 200/199*debit)
    (paid : 200/199*base ≤ rate*floor) :
    rate * (loss-floor) ≤
      200/199 * (if direct then 0 else max 0 (debit-base)) := by
  split
  · rename_i h
    rw [mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos pos (sub_nonpos.mpr (cert h))
  · linarith only [paid, marginal, le_max_right (0:ℝ) (debit-base)]

theorem gateBudget (rate allowance residual loss : ℝ)
    (choice : (rate = 1-399/640 ∧ allowance = 1430/10^6 ∧ residual ≤ 67/10^6) ∨
              (rate = 49/50-399/640 ∧ allowance = 1355/10^6 ∧ residual ≤ 63/10^6))
    (bound : rate*(loss-3820/10^6-1/10^12) ≤ 200/199*(251/250)*residual) :
    200/199*allowance ≤ rate*(3820/10^6) ∧ loss < 4/1000 := by
  rcases choice with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> constructor <;> linarith

end AkitaDirect
