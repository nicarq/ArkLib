import Pool.BridgePrice
import Pool.WeightedDeletion

namespace PooledCost.SignedEnvelope

def polynomial (x : ℚ) : ℚ :=
  (7732532887253 + 1940385354540*x + 2844697532612*x^2 + 1770492646845*x^3 -
   556147703254*x^4 - 183101123808*x^5 + 53448510476*x^6) / 10^16

theorem segment (a b c d e f g t : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₀ : 0 ≤ a)
    (h₁ : 0 ≤ 6*a + b)
    (h₂ : 0 ≤ 15*a + 5*b + c)
    (h₃ : 0 ≤ 20*a + 10*b + 4*c + d)
    (h₄ : 0 ≤ 15*a + 10*b + 6*c + 3*d + e)
    (h₅ : 0 ≤ 6*a + 5*b + 4*c + 3*d + 2*e + f)
    (h₆ : 0 ≤ a + b + c + d + e + f + g) :
    0 ≤ a + b*t + c*t^2 + d*t^3 + e*t^4 + f*t^5 + g*t^6 := by
  have hn : 0 ≤ 1-t := sub_nonneg.mpr ht'
  calc
    _ ≤ a*(1-t)^6 + (6*a+b)*t*(1-t)^5 + (15*a+5*b+c)*t^2*(1-t)^4 +
        (20*a+10*b+4*c+d)*t^3*(1-t)^3 + (15*a+10*b+6*c+3*d+e)*t^4*(1-t)^2 +
        (6*a+5*b+4*c+3*d+2*e+f)*t^5*(1-t) + (a+b+c+d+e+f+g)*t^6 := by positivity
    _ = _ := by ring

theorem price {n : ℕ} (w v e : Fin n → ℚ) (l m c : ℚ)
    (lo : 0 ≤ m) (hi : m ≤ 44) (pos : ∀ i, 0 < w i)
    (mass : ∑ i, w i ≤ 1)
    (line : ∀ x, l + m*(19190611/32000000 + x/20) ≤ polynomial x)
    (input : c ≤ ∑ i, (v i + e i)) (correction : ∀ i, 0 ≤ e i) :
    l + m*(19190611/32000000+c) ≤ polynomial 0*(1-∑ i, w i) +
      ∑ i, (w i * polynomial (20*v i/w i) + 44*e i) := by
  have casesPrice (i : Fin n) :
      w i*(1*(l+m*(19190611/32000000))) + m*v i ≤ w i * polynomial (20*v i/w i) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (line _) (pos i).le)
    apply le_of_eq
    have nz := (pos i).ne'
    field_simp
    ring
  have h := BridgePrice.support w v e (fun i => w i * polynomial (20*v i/w i))
    l m (19190611/32000000) 1 (19190611/32000000) 0 c (polynomial 0) 0 lo hi mass
    (by simpa using line 0) input correction casesPrice (by ring_nf; exact le_rfl)
  simpa using h

theorem extract (n d e r : ℚ) (active : 4*728 ≤ d + 11/30*e)
    (lost : 76/10*e ≤ 50/1000*r) (deleted : r ≤ 18*(3322+1024*8))
    (weighted : n ≤ d+e) :
    12536 + (132/86)*n ≤ 76/10*d := by
  linarith only [active, lost, deleted, weighted]

theorem budget (joint x y : ℚ)
    (bound : joint ≤ 1/10^9 + 200/199 * (1/65536 + x + y))
    (response : 10^9*x ≤ 1060207) (image : 10^9*y ≤ 2328037) :
    10^9*joint ≤ 3420607 := by
  linarith only [bound, response, image]

end PooledCost.SignedEnvelope
