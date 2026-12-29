import PoolDigits
import PoolSupport

open Finset EarlyRows
open scoped Classical
noncomputable section
namespace AkitaOriginal.Stock

private theorem cosh_third {θ : ℝ} (ht : |θ| = 1 / 48) :
    Real.cosh (16 * (2 * θ)) ≤ 1.2306 := by
  have h : Real.cosh (16 * (2 * θ)) ≤ Real.cosh ((2 / 3 : ℚ) : ℝ) := by
    rw [Real.cosh_le_cosh, abs_mul, abs_mul, ht]
    norm_num
  apply h.trans
  refine (cosh_le_coshU (by norm_num) (by norm_num)).trans ?_
  rw [show (1.2306 : ℝ) = ((12306 / 10000 : ℚ) : ℝ) by norm_num, Rat.cast_le]
  decide +kernel

private theorem chord_third {θ v : ℝ} (ht : |θ| = 1 / 48) (hv : |v| ≤ 32) :
    Real.cosh (θ * v) ≤ 1 + (0.2306 / 1024) * v ^ 2 := by
  have hs : (v / 2) ^ 2 ≤ 256 := by
    obtain ⟨ha,hb⟩ := abs_le.mp hv
    nlinarith
  have hc := cosh_chord (2 * θ) hs
  rw [show 2 * θ * (v / 2) = θ * v by ring] at hc
  refine hc.trans ?_
  have h := mul_le_mul_of_nonneg_left (cosh_third ht) (sq_nonneg v)
  linarith only [h]

def cellWeight (e : ℝ) : ℝ := 1 + (0.2306 / 131072) * e

theorem cellWeight_nn {e : ℝ} (he : 0 ≤ e) : 0 ≤ cellWeight e := by
  unfold cellWeight
  positivity

theorem cellWeight_mono : Monotone cellWeight := by
  intro a b h
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num))

theorem cell_mgf (hc : 13 * #(AkitaFilter.shell 128 31) ≤ 20 * #core)
    {x : Vector} (hb : ∀ i, |x i| ≤ 32) {θ : ℝ} (ht : |θ| = 1 / 48)
    (cols r p : ℕ) (k : Fin 128) :
    mean (fun c => Real.exp (θ * rowDot (twistCell x cols r p k) c)) ≤
    20 / 13 * cellWeight (cellSq x cols r p) ^ 31 := by
  refine (core_mgf hc _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (div_nonneg (sum_nonneg fun i _ => (Real.cosh_pos _).le) (by norm_num))
  have hh (j : Fin 128) : |twistCell x cols r p k j| ≤ 32 := by
    simp only [twistCell, tw_eq, sourceCell]
    split <;> simpa using (show |(x _ : ℝ)| ≤ 32 by exact_mod_cast hb _)
  have he := sum_le_sum (s := univ) (fun i _ => chord_third ht (hh i))
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, cellSq_twist] at he
  unfold cellWeight
  rw [nsmul_eq_mul, Nat.cast_ofNat] at he
  linarith only [he]

theorem seven_product (a : Fin 7 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∏ i, a i ^ 31 ≤ ((∑ i, a i) / 7) ^ 217 := by
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ => 1 / 7) a
    (by intros; norm_num) (by simp) (fun i _ => ha i)
  rw [← mul_sum] at h
  have he := pow_le_pow_left₀
    (prod_nonneg (fun i _ => Real.rpow_nonneg (ha i) _)) h 217
  rw [← prod_pow, one_div, ← div_eq_inv_mul] at he
  refine le_trans (le_of_eq ?_) he
  refine prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_mul_natCast (ha i), ← Real.rpow_natCast (a i) 31]
  norm_num

theorem cellWeight_seven {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 57344) :
    cellWeight e ^ 217 ≤ 1 + 1150000000 * (e / 57344) := by
  have hw0 : 0 ≤ 1 - e / 57344 := by linarith
  have hw1 : 0 ≤ e / 57344 := by positivity
  have hp : cellWeight 57344 ^ 217 ≤ 1150000000 := by
    norm_num [cellWeight]
  have hc := (convexOn_pow (𝕜 := ℝ) 217).2 (x := 1) (y := cellWeight 57344)
    (show 0 ≤ (1 : ℝ) by norm_num) (cellWeight_nn (by norm_num)) hw0 hw1 (by ring)
  simp only [smul_eq_mul, one_pow] at hc
  rw [show (1 - e / 57344) * 1 + e / 57344 * cellWeight 57344 = cellWeight e by
    unfold cellWeight; ring] at hc
  linarith only [hc, hw1, mul_le_mul_of_nonneg_left hp hw1]

theorem seven_secant (e : Fin 7 → ℝ) (h0 : ∀ i, 0 ≤ e i) (h1 : ∀ i, e i ≤ 57344) :
    ∏ i, cellWeight (e i) ^ 31 ≤ 1 + 1150000000 * ((∑ i, e i) / 401408) := by
  have he : (∑ i, cellWeight (e i)) / 7 = cellWeight ((∑ i, e i) / 7) := by
    unfold cellWeight
    rw [sum_add_distrib, sum_const, ← mul_sum]
    norm_num
    ring
  have hh := seven_product (fun i => cellWeight (e i)) (fun i => cellWeight_nn (h0 i))
  rw [he] at hh
  have hb : (∑ i, e i) / 7 ≤ 57344 := by
    have h := sum_le_sum (s := univ) (fun i _ => h1 i)
    norm_num at h
    linarith only [h]
  apply (hh.trans (cellWeight_seven (div_nonneg (sum_nonneg fun i _ => h0 i) (by norm_num))
    hb)).trans
  exact le_of_eq (by ring)

theorem eight_secant (e : Fin 8 → ℝ) (h0 : ∀ i, 0 ≤ e i) (h1 : ∀ i, e i ≤ 57344)
    (hb : e 7 ≤ 224) :
    ∏ i, (20 / 13 * cellWeight (e i) ^ 31) ≤
      32 * (1 + 1150000000 * ((∑ i, e i) / 401408)) := by
  have hs : ∏ i : Fin 7, cellWeight (e i.castSucc) ^ 31 ≤
      1 + 1150000000 * ((∑ i, e i) / 401408) := by
    refine (seven_secant (fun i : Fin 7 => e i.castSucc)
      (fun i => h0 _) (fun i => h1 _)).trans ?_
    rw [Fin.sum_univ_castSucc e]
    linarith only [h0 (Fin.last 7)]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    Fin.prod_univ_castSucc (fun i : Fin 8 => cellWeight (e i) ^ 31), mul_comm _ (_ ^ 31),
    ← mul_assoc]
  apply mul_le_mul _ hs (prod_nonneg fun i _ => pow_nonneg (cellWeight_nn (h0 _)) _)
    (by norm_num)
  have hk : (20 / 13 : ℝ) ^ 8 * cellWeight 224 ^ 31 ≤ 32 := by norm_num [cellWeight]
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (cellWeight_nn (h0 _)) (cellWeight_mono hb) _) (by positivity)) hk

end AkitaOriginal.Stock
