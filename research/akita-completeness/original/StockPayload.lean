import First
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset
open scoped Classical

namespace AkitaOriginal.Stock

theorem unary_bound (z : ℤ) :
    (81920 : ℤ) * ((zigzag z / 256 : ℕ) : ℤ) ≤ z ^ 2 + 98304 := by
  let u := zigzag z / 256
  have h : 128 * (u : ℤ) ≤ |z| := by
    unfold u zigzag
    split_ifs with hn
    · rw [abs_of_nonneg hn]
      omega
    · rw [abs_of_neg (lt_of_not_ge hn)]
      omega
  have hh := pow_le_pow_left₀ (by omega) h 2
  rw [sq_abs] at hh
  have hd : 0 ≤ ((u : ℤ) - 2) * ((u : ℤ) - 3) := by
    by_cases he : (u : ℤ) ≤ 2
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  change (81920 : ℤ) * u ≤ z ^ 2 + 98304
  nlinarith

theorem terminal_payload (z : Vector) (hc : energy 16384 z ≤ 1135350370) :
    riceBytes z ≤ 22622 := by
  have h : (81920 : ℤ) * (↑(∑ i ∈ range 16384, (9 + zigzag (z i) / 256)) : ℤ)
      ≤ energy 16384 z + 16384 * (98304 + 9 * 81920) := by
    unfold energy
    push_cast
    rw [mul_sum]
    refine (sum_le_sum fun i _ => show _ ≤ z i ^ 2 + (98304 + 9 * 81920) from ?_).trans ?_
    · have h := unary_bound (z i)
      push_cast at h
      linarith only [h]
    · rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      norm_num
  unfold riceBytes
  omega

theorem terminal_admits (z : Vector) :
    admits 6 z ↔ inRange 16384 (-32768) 32767 z ∧ energy 16384 z ≤ 1135350370 := by
  rw [admits] <;> try decide
  exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,(terminal_payload z h.2).trans (by decide)⟩⟩

theorem terminal_bytes (z : Vector) (hc : admits 6 z)
    (nonces : ℕ) (hn : nonces ≤ 1031) :
    49556 + nonces + riceBytes z ≤ 73209 := by
  have := terminal_payload z ((terminal_admits z).mp hc).2
  omega

end AkitaOriginal.Stock
