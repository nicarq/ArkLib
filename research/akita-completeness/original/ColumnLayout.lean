import StockFold

open Finset

namespace AkitaOriginal.Stock

theorem pack_cell (x y : Vector) (k i : ℕ) (hi : i < 128)
    (h : ∀ j < 128, x (128 * k + j) = y j) :
    pack x (128 * k + i) = pack y i := by
  simp only [pack, show (128 * k + i) / 128 = k by omega,
    show (128 * k + i) % 16 = i % 16 by omega,
    show (128 * k + i) / 16 % 4 = i / 16 % 4 by omega,
    show (128 * k + i) % 128 = i by omega,
    Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, Nat.zero_mul, Nat.zero_add,
    Nat.mul_comm k 128, Nat.add_assoc]
  split
  · apply h
    omega
  · split <;> rw [h _ (by omega), h _ (by omega)]

def planeTwo (z : Vector) (k d : ℕ) : Vector :=
  fun j => digit 16 d (representative 16 3 (z (128 * k + j)))

theorem next_two_plane (u : Tape) (p : Point) (x : Vector) (m : Mask)
    (k d i : ℕ) (hk : k < 1024) (hd : d < 3) (hi : i < 128) :
    next u two p x m (128 * (3 * k + d) + i) =
      pack (planeTwo (response two x m) k d) i := by
  have ht : two ≠ root := by decide
  rw [next, ite_eq_right ht]
  apply pack_cell _ _ _ i hi
  intro j hj
  have hz : 128 * (3 * k + d) + j < two.zWidth := by
    change _ < 393216
    omega
  simp only [foldParts, List.cons_append, concat, ite_eq_left hz]
  change decompose 16 3 128 (response two x m) _ = _
  simp only [decompose, planeTwo,
    show (128 * (3 * k + d) + j) / (128 * 3) = k by omega,
    show (128 * (3 * k + d) + j) / 128 % 3 = d by omega,
    show (128 * (3 * k + d) + j) % 128 = j by omega, Nat.mul_comm k 128]

def sourceTwo (j d : ℕ) := (171 * (j + 512 - d)) % 512

theorem destinations_two (k j d : ℕ) (hk : k < 1024) (hj : j < 512) (hd : d < 3) :
    (3 * k + d) % 512 = j ↔ k = sourceTwo j d ∨ k = sourceTwo j d + 512 := by
  unfold sourceTwo
  omega


def pairedSourceTwo (j a : ℕ) := sourceTwo j (a % 3) + 512 * (a / 3)

def destinationRowTwo (j a : ℕ) := (3 * pairedSourceTwo j a + a % 3) / 512

theorem pairedSourceTwo_lt (j a : ℕ) (ha : a < 6) : pairedSourceTwo j a < 1024 := by
  unfold pairedSourceTwo sourceTwo
  omega

theorem pairedSourceTwo_index (j a : ℕ) (hj : j < 512) (ha : a < 6) :
    3 * pairedSourceTwo j a + a % 3 = 512 * destinationRowTwo j a + j := by
  have h := (destinations_two _ j _ (pairedSourceTwo_lt j a ha) hj
    (Nat.mod_lt a (show 0 < 3 by decide))).mpr (by unfold pairedSourceTwo; omega)
  unfold destinationRowTwo
  omega

theorem destinationRowTwo_lt (j a : ℕ) (ha : a < 6) : destinationRowTwo j a < 6 := by
  have h := pairedSourceTwo_lt j a ha
  unfold destinationRowTwo
  omega

theorem pairedSourceTwo_inj (j a b : ℕ) (hj : j < 512) (ha : a < 6) (hb : b < 6)
    (h : destinationRowTwo j a = destinationRowTwo j b) : a = b := by
  have h₁ := pairedSourceTwo_index j a hj ha
  have h₂ := pairedSourceTwo_index j b hj hb
  have he : a % 3 = b % 3 := by omega
  unfold pairedSourceTwo at h₁ h₂
  rw [he] at h₁
  omega

def cellEnergy (x : Vector) (k : ℕ) : ℤ := ∑ i ∈ range 128, x (128 * k + i) ^ 2

theorem column_two_energy (u : Tape) (p : Point) (x : Vector) (m : Mask)
    (j : ℕ) (hj : j < 512) :
    ∑ r ∈ range 6, cellEnergy (next u two p x m) (512 * r + j) =
    ∑ a ∈ range 6, cellEnergy (pack
      (planeTwo (response two x m) (pairedSourceTwo j a) (a % 3))) 0 := by
  symm
  refine sum_bij (fun a _ => destinationRowTwo j a) (fun a ha =>
    mem_range.mpr <| destinationRowTwo_lt j a (mem_range.mp ha))
    (fun a ha b hb => pairedSourceTwo_inj j a b hj (mem_range.mp ha) (mem_range.mp hb)) ?_ ?_
  · intro r hr
    have hr' := mem_range.mp hr
    let k := (512 * r + j) / 3
    let d := (512 * r + j) % 3
    have hk : k < 1024 := by unfold k; omega
    have hd : d < 3 := by unfold d; omega
    have he : 3*k + d = 512 * r + j := by unfold k d; omega
    have H := (destinations_two k j d hk hj hd).mp (by omega)
    refine ⟨d + 3*(k/512), mem_range.mpr (by omega), ?_⟩
    simp only [destinationRowTwo, pairedSourceTwo,
      show (d + 3*(k/512)) % 3 = d by omega,
      show (d + 3*(k/512)) / 3 = k/512 by omega]
    have hs : sourceTwo j d < 512 := by unfold sourceTwo; omega
    omega
  · intro a ha
    rw [← pairedSourceTwo_index j a hj (mem_range.mp ha)]
    unfold cellEnergy
    refine sum_congr rfl ?_
    intro i hi
    rw [next_two_plane u p x m _ _ i (pairedSourceTwo_lt j a (mem_range.mp ha))
      (Nat.mod_lt a (by decide)) (mem_range.mp hi), Nat.mul_zero, Nat.zero_add]

end AkitaOriginal.Stock
