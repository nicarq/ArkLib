import ColumnLayout

namespace AkitaOriginal.Stock

theorem widths_one :
    widths one = [1572864, 450560, 1802240, 4096, 16384, 8192, 2048,
      32768, 8192, 1024, 1024, 4096, 4096, 512, 512] := by decide

def planeOne (d l : ℕ) (z : Vector) (k : ℕ) : Vector :=
  fun i => decompose 16 d l z (128 * k + i)

theorem response_one (u : Tape) (p : Point) (x : Vector) (m : Mask)
    (k i : ℕ) (hk : k < 12288) (hi : i < 128) :
    next u one p x m (128 * k + i) =
      pack (planeOne 3 2048 (response one x m) k) i := by
  rw [next, ite_eq_right (show one ≠ root by decide)]
  apply pack_cell _ _ _ i hi
  intro j hj
  have hz : 128*k+j < one.zWidth := by
    change _ < 1572864
    omega
  simp only [foldParts, List.cons_append, concat, ite_eq_left hz]
  rfl

theorem opening_one (u : Tape) (p : Point) (x : Vector) (m : Mask)
    (r k i : ℕ) (hr : r < 110) (hk : k < 32) (hi : i < 128) :
    next u one p x m (128 * (12288 + 32*r + k) + i) =
      pack (planeOne 8 256 (openingEarly one p x) (32*r+k)) i := by
  rw [next, ite_eq_right (show one ≠ root by decide)]
  apply pack_cell _ _ _ i hi
  intro j hj
  let a := 128*(12288+32*r+k)+j
  have hz : ¬ a < one.zWidth := by
    change ¬ 128*(12288+32*r+k)+j < 1572864
    omega
  have he : a - one.zWidth < one.blocks * one.openWidth * one.planes := by
    change 128*(12288+32*r+k)+j - 1572864 < 450560
    omega
  have ha : a - one.zWidth = 128*(32*r+k)+j := by
    change 128*(12288+32*r+k)+j - 1572864 = _
    omega
  change concat _ a = _
  simp only [foldParts, List.cons_append, concat, ite_eq_right hz]
  rw [ite_eq_left he, ha]
  rfl

theorem image_one (u : Tape) (p : Point) (x : Vector) (m : Mask)
    (t k i : ℕ) (ht : t < 110) (hk : k < 128) (hi : i < 128) :
    next u one p x m (128 * (15808 + 128*t + k) + i) =
      pack (planeOne 8 256 (images u one x) (128*t+k)) i := by
  rw [next, ite_eq_right (show one ≠ root by decide)]
  apply pack_cell _ _ _ i hi
  intro j hj
  let a := 128*(15808+128*t+k)+j
  let b := a - one.zWidth - one.blocks * one.openWidth * one.planes
  have hz : ¬ a < one.zWidth := by
    change ¬ 128*(15808+128*t+k)+j < 1572864
    omega
  have he : ¬ a - one.zWidth < one.blocks * one.openWidth * one.planes := by
    change ¬ 128*(15808+128*t+k)+j - 1572864 < 450560
    omega
  have ht' : b < one.blocks * one.tWidth := by
    change 128*(15808+128*t+k)+j - 1572864 - 450560 < 1802240
    omega
  have ha : b = 128*(128*t+k)+j := by
    change 128*(15808+128*t+k)+j - 1572864 - 450560 = _
    omega
  change concat _ a = _
  simp only [foldParts, List.cons_append, concat, ite_eq_right hz, ite_eq_right he]
  dsimp only [b] at ha
  rw [ite_eq_left ht', ha]
  rfl

theorem widths_one_all (u : Tape) (p : Point) (x : Vector) (m : Mask) :
    (foldParts u one p x m).map Prod.fst = widths one := by
  have h : ¬ (one = four ∨ one = five) := by decide
  have hd : one.degree = 2048 := by decide
  simp only [widths, foldParts, suffix, compressed, compression, quotient, ite_eq_right h,
    ite_eq_left hd, List.map_append, List.map_cons, List.map_nil]

theorem pair_opening109 (u : Tape) (p : Point) (x : Vector) (m : Mask)
    (k i : ℕ) (hk : 416 ≤ k) (hk' : k < 448) (hi : i < 128) :
    next u one p x m (128 * (15*1024 + k) + i) =
      pack (planeOne 8 256 (openingEarly one p x) (32*109+(k-416))) i ∧
    next u one p x m (128 * (15*1024 + k + 512) + i) =
      pack (planeOne 8 256 (images u one x) (128*3+(96+(k-416)))) i := by
  constructor
  · rw [show 15*1024+k = 12288+32*109+(k-416) by omega]
    exact opening_one u p x m 109 _ i (by decide) (by omega) hi
  · rw [show 15*1024+k+512 = 15808+128*3+(96+(k-416)) by omega]
    exact image_one u p x m 3 _ i (by decide) (by omega) hi

theorem pair_opening64_65 (u : Tape) (p : Point) (x : Vector) (m : Mask)
    (r k i : ℕ) (hr : r < 2) (hk : k < 32) (hi : i < 128) :
    next u one p x m (128 * (14*1024 + 32*r + k + 512) + i) =
      pack (planeOne 8 256 (openingEarly one p x) (32*(80+r)+k)) i := by
  rw [show 14*1024+32*r+k+512 = 12288+32*(80+r)+k by omega]
  exact opening_one u p x m _ k i (by omega) hk hi

theorem a_quotient_one (u : Tape) (p : Point) (x : Vector) (m : Mask)
    (k i : ℕ) (hk : k < 128) (hi : i < 128) :
    next u one p x m (128 * (29920+k) + i) =
      pack (planeOne 8 2048 (aQuotient u one (images u one x) (response one x m) m) k) i := by
  rw [next, ite_eq_right (show one ≠ root by decide)]
  apply pack_cell _ _ _ i hi
  intro j hj
  let a := 128*(29920+k)+j
  have h : ¬ (one = four ∨ one = five) := by decide
  have hd : one.degree = 2048 := by decide
  change concat _ a = _
  simp only [foldParts, suffix, quotient, ite_eq_right h, ite_eq_left hd,
    List.cons_append, List.nil_append, concat]
  simp only [show one.zWidth = 1572864 from rfl,
    show one.blocks * one.openWidth * one.planes = 450560 from rfl,
    show one.blocks * one.tWidth = 1802240 from rfl,
    show one.openWidth * one.planes = 4096 from rfl,
    show one.degree * one.planes = 16384 from rfl]
  split_ifs <;> try omega
  rw [show a - 1572864 - 450560 - 1802240 - 4096 = 128*k+j by omega]
  rfl

theorem pair_compression_high (u : Tape) (p : Point) (x : Vector) (m : Mask)
    (k i : ℕ) (hk : (240 ≤ k ∧ k < 256) ∨ (320 ≤ k ∧ k < 328)) (hi : i < 128) :
    next u one p x m (128 * (29*1024+k) + i) =
      pack (planeOne 8 2048 (aQuotient u one (images u one x) (response one x m) m) (k-224)) i := by
  rw [show 29*1024+k = 29920+(k-224) by omega]
  exact a_quotient_one u p x m _ i (by omega) hi

end AkitaOriginal.Stock
