import Pool.LowWindows

namespace PooledCost.FZeroWindow

open Finset

def bitSlot (b t : ℕ) := 152 + (6 + b) / 8 + t

def chosen (b p : ℕ) := (11 * (p / 16) + 32 - bitSlot b 0 % 32) % 32

theorem bit_placement (b t u : ℕ) (hu : u < 256) :
    128 + (50688 + 2048*t + 256*b + u) / 2048 = bitSlot b t := by
  unfold bitSlot
  omega

theorem covers (b p : ℕ) (hb : b < 8) (hp : p < 512) :
    let c := bitSlot b (chosen b p)
    chosen b p < 32 ∧ 48*c + p%16 < 12288 ∧ (48*c + p%16) % 512 = p := by
  dsimp [chosen, bitSlot]
  omega

theorem paired (j : ℕ) (hj : j < 512) :
    (3 * ((171 * j) % 512)) % 512 = j := by
  rw [Nat.mul_mod_mod, ← Nat.mul_assoc]
  change 513*j%512 = j
  rw [Nat.mul_mod, Nat.mod_eq_of_lt hj, show 513 % 512 = 1 by decide,
    one_mul, Nat.mod_eq_of_lt hj]

theorem every_column (b j : ℕ) (hb : b < 8) (hj : j < 512) :
    ∃ t k : ℕ, t < 32 ∧ k < 16 ∧ 48 * bitSlot b t + k < 12288 ∧
      3 * ((48 * bitSlot b t + k) % 512) % 512 = j := by
  let p := 171*j % 512
  have h := covers b p hb (Nat.mod_lt _ (by decide))
  exact ⟨chosen b p, p%16, h.1, Nat.mod_lt _ (by decide), h.2.1,
    by rw [h.2.2]; exact paired j hj⟩

def shift (b k g : ℕ) := (128 + 8*k - 16*((6+b)%8) - g) % 128

theorem in_plane (b k g u l : ℕ) (hg : g < 9) (hu : u < 8) (hl : l < 16) :
    let offset := 16 * ((128 + 8*k + u - shift b k g) % 128) + l
    offset = 256*((6+b)%8) + 16*(g+u) + l ∧ 16*(g+u) + l < 256 := by
  dsimp [shift]
  omega

theorem different (b k g h : ℕ) (hg : g < 9) (hh : h < 9) :
    shift b k g = shift b k h → g = h := by
  unfold shift
  omega

end PooledCost.FZeroWindow
