import Pool.BridgePrice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

namespace PooledCost.BundleChoice

variable {I B : Type}

theorem quota [DecidableEq I] (R : Finset I → ℤ) (S : Finset I) (k : ℤ)
    (opt : ∀ T ⊆ S, k * T.card - R T ≤ k * S.card - R S)
    (J : Finset I) (sub : J ⊆ S) :
    R S - R (S \ J) ≤ k * J.card := by
  have card : ((S \ J).card : ℤ) + J.card = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  linarith only [opt (S \ J) Finset.sdiff_subset, congrArg (fun n => k*n) card]

theorem bands [DecidableEq B] (b : I → B) (R D : Finset I → ℤ) (S T : Finset I) (k h : ℤ)
    (hpos : 0 ≤ h) (sub : T ⊆ S)
    (loss : D S ≤ R S + 2*h) (monotone : R T ≤ D T)
    (initial : k*T.card - R T - (2*h+1)*(T.image b).card ≤
      k*S.card - R S - (2*h+1)*(S.image b).card)
    (final : k*S.card - D S ≤ k*T.card - D T) :
    T.image b = S.image b := by
  have below := Finset.image_mono (f := b) sub
  by_contra ne
  have lt := Finset.card_lt_card (show T.image b ⊂ S.image b from
    ⟨below, fun rev => ne (Finset.Subset.antisymm below rev)⟩)
  have gap : ((T.image b).card : ℤ) + 1 ≤ (S.image b).card := by
    exact_mod_cast lt
  have paid := mul_le_mul_of_nonneg_left gap (show 0 ≤ 2*h+1 by linarith)
  linarith only [initial, final, loss, monotone, paid]

theorem room (m c a : ℕ) (many : 192 ≤ m) (rank : c ≤ 23038) (count : a ≤ 3) :
    2*c + (2*764+1)*a + 25 ≤ 264*m := by
  omega

theorem remaining (joint x k z : ℚ)
    (bound : joint ≤ 1/10^9 + 200/199 * (1/65536 + x + k + z))
    (response : 10^9*x ≤ 1060207) (known : 10^9*k ≤ 1848870)
    (last : 10^9*z ≤ 1055663) : joint ≤ 1/250 :=
  SeparateRetry.sufficient joint x (k+z) (by linarith only [bound])
    (by linarith only [response, known, last])

theorem near (joint x k z : ℚ)
    (bound : joint ≤ 1/10^9 + 200/199 * (1/65536 + x + k + z))
    (response : 10^9*x ≤ 1060207) (known : 10^9*k ≤ 2873958)
    (inside : z ≤ 0) : 10^9*joint ≤ 3969272 := by
  linarith only [bound, response, known, inside]

end PooledCost.BundleChoice
