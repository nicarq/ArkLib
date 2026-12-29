import PaperLib.Combinatorics.Additive.Kneser
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
open scoped Pointwise

namespace AkitaOriginal.Stock.SignedLag

abbrev Position := ZMod 256

def lost (s : Finset Position) (x : Position) := s.filter fun a => a + x ∉ s

def closeShifts (s : Finset Position) (i : ℕ) :=
  univ.filter fun x => #(lost s x) ≤ i

theorem mem_close {s : Finset Position} {i : ℕ} {x : Position} :
    x ∈ closeShifts s i ↔ #(lost s x) ≤ i := by simp [closeShifts]

theorem zero_close (s : Finset Position) (i : ℕ) : 0 ∈ closeShifts s i := by
  rw [mem_close]
  have he : lost s 0 = ∅ := by
    ext a
    simp [lost]
  simp [he]

theorem distance (s : Finset Position) (x y : Position) :
    #(lost s (x + y)) ≤ #(lost s x) + #(lost s y) := by
  have h : lost s (x + y) ⊆ lost s x ∪ (lost s y).image (· - x) := by
    intro a ha
    obtain ⟨ha, hn⟩ := mem_filter.mp ha
    by_cases hx : a + x ∈ s
    · exact mem_union_right _ (mem_image.mpr ⟨a + x,
        mem_filter.mpr ⟨hx, by simpa only [add_assoc] using hn⟩, add_sub_cancel_right a x⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ha, hx⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem half_or_zero {x : Position} (h : x + x = 0) : x = 0 ∨ x = 128 := by
  have he := congrArg ZMod.val h
  rw [ZMod.val_add, ZMod.val_zero] at he
  have hx := ZMod.val_lt x
  have hg : x.val = 0 ∨ x.val = 128 := by omega
  rcases hg with hg | hg
  · exact Or.inl (ZMod.val_injective 256 (hg.trans (by decide)))
  · exact Or.inr (ZMod.val_injective 256 (hg.trans (by decide)))

private theorem no_double {S : AddSubgroup Position} (hn : 128 ∉ S)
    (x : Position) (hx : x ∈ S) (n : ℕ) (h : 2 ^ n • x = 0) : x = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', mul_smul, two_smul] at h
    exact ih ((half_or_zero h).resolve_right (fun h' => hn (h' ▸ S.nsmul_mem hx (2 ^ n))))

theorem no_period {s : Finset Position} (hz : 0 ∈ s) (hn : 128 ∉ s) :
    #s.addStabilizer ≤ 1 := by
  have he : s.Nonempty := ⟨_, hz⟩
  have hm : (128 : Position) ∉ AddAction.stabilizer Position s := by
    intro hm
    have h := (mem_addStabilizer_iff he).mp ((mem_addStabilizer_iff_mem_stabilizer he).mpr hm)
    apply hn
    rw [← h]
    exact mem_vadd_finset.mpr ⟨0, hz, add_zero _⟩
  have ho (x : Position) (hx : x ∈ s.addStabilizer) : x = 0 := by
    apply no_double hm x ((mem_addStabilizer_iff_mem_stabilizer he).mp hx) 8
    rw [nsmul_eq_mul, show 2 ^ 8 = 256 by decide, ZMod.natCast_self, zero_mul]
  exact card_le_one.mpr fun a ha b hb => (ho a ha).trans (ho b hb).symm

variable {s : Finset Position}

theorem subadditive (hs : #s = 31) (hn : ∀ a ∈ s, a + 128 ∉ s)
    (i j : ℕ) (hij : i + j ≤ 30) :
    #(closeShifts s i) + #(closeShifts s j) ≤ #(closeShifts s (i + j)) + 1 := by
  have hi := zero_close s i
  have hj := zero_close s j
  have h : closeShifts s i + closeShifts s j ⊆ closeShifts s (i + j) := by
    intro l hl
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hl
    exact mem_close.mpr ((distance s x y).trans
      (Nat.add_le_add (mem_close.mp hx) (mem_close.mp hy)))
  have hz : 0 ∈ closeShifts s i + closeShifts s j := mem_add.mpr ⟨0, hi, 0, hj, zero_add _⟩
  have hp : (128 : Position) ∉ closeShifts s i + closeShifts s j := by
    intro hx
    have h' := mem_close.mp (h hx)
    have he : lost s 128 = s := filter_true_of_mem hn
    rw [he, hs] at h'
    omega
  exact (card_add_card_le_card_add_add_card_stabilizer ⟨_, hi⟩ ⟨_, hj⟩).trans
    (Nat.add_le_add (card_le_card h) (no_period hz hp))

theorem growth (hs : #s = 31) (hn : ∀ a ∈ s, a + 128 ∉ s)
    (d k : ℕ) (hk : k * d ≤ 30) :
    k * (#(closeShifts s d) - 1) + 1 ≤ #(closeShifts s (k * d)) := by
  induction k with
  | zero =>
    rw [zero_mul, zero_mul, zero_add]
    exact card_pos.mpr ⟨_, zero_close _ _⟩
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    have h := subadditive hs hn (k * d) d hk
    rw [Nat.succ_mul, Nat.succ_mul]
    have hd := card_pos.mpr (show (closeShifts s d).Nonempty from ⟨0, zero_close _ _⟩)
    specialize ih (by omega)
    omega

theorem overlaps (s : Finset Position) (x : Position) :
    #({a ∈ s | a + x ∈ s}) = #s - #(lost s x) := by
  have h := card_filter_add_card_filter_not (s := s) (fun a => a + x ∈ s)
  unfold lost
  omega

theorem incidence (s : Finset Position) (a : Position) :
    ∑ x : Position, (if a + x ∈ s then 1 else 0 : ℕ) = #s := by
  rw [← card_filter]
  exact card_bij (fun x _ => a + x) (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ h => add_left_cancel h)
    (fun y hy => ⟨y - a, mem_filter.mpr ⟨mem_univ _, by simpa using hy⟩, add_sub_cancel _ _⟩)

theorem total (hs : #s = 31) :
    ∑ i ∈ range 31, #(closeShifts s i) = 961 := by
  have col (x : Position) : (∑ i ∈ range 31, if #(lost s x) ≤ i then 1 else 0 : ℕ) =
      #({a ∈ s | a + x ∈ s}) := by
    rw [← card_filter, overlaps, hs, ← Nat.card_Ico]
    congr 1
    ext
    simp [and_comm]
  simp only [closeShifts, card_filter]
  rw [sum_comm]
  simp_rw [col, card_filter]
  rw [sum_comm]
  simp_rw [incidence]
  simp [hs]

theorem overlap_bound (hs : #s = 31) (hn : ∀ a ∈ s, a + 128 ∉ s) (d : ℕ) :
    (∑ i ∈ range 31, i / d) * (#(closeShifts s d) - 1) ≤ 930 := by
  have h : ∑ i ∈ range 31, (i / d * (#(closeShifts s d) - 1) + 1) ≤ 961 := by
    rw [← total hs]
    refine sum_le_sum fun i hi => ?_
    have hd := Nat.div_mul_le_self i d
    have hf : closeShifts s (i / d * d) ⊆ closeShifts s i :=
      fun _ hx => mem_close.mpr ((mem_close.mp hx).trans hd)
    exact (growth hs hn _ _ (hd.trans (Nat.le_of_lt_succ (mem_range.mp hi)))).trans
      (card_le_card hf)
  rw [sum_add_distrib, ← Finset.sum_mul] at h
  simp only [sum_const, card_range, smul_eq_mul, mul_one] at h
  omega

theorem reflected (s : Finset Position) (x : Position) : #(lost s (-x)) = #(lost s x) := by
  have h : #({a ∈ s | a + -x ∈ s}) = #({a ∈ s | a + x ∈ s}) := by
    refine card_bij (fun a _ => a + -x) ?_ (fun _ _ _ _ e => add_right_cancel e) ?_
    · intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).2, by simpa using (mem_filter.mp ha).1⟩
    · intro a ha
      exact ⟨a + x, mem_filter.mpr ⟨(mem_filter.mp ha).2,
        by simpa using (mem_filter.mp ha).1⟩, by simp⟩
  rw [overlaps, overlaps] at h
  have h₁ : #(lost s (-x)) ≤ #s := card_filter_le _ _
  have h₂ : #(lost s x) ≤ #s := card_filter_le _ _
  omega

theorem paired (t : Finset Position) (hz : 0 ∉ t) (hh : 128 ∉ t)
    (hn : ∀ x ∈ t, -x ∈ t) : ∃ n, #t = 2 * n := by
  let p (x : Position) := x.val < (-x).val
  have : DecidablePred p := fun _ => inferInstanceAs (Decidable (_ < _))
  have hne (x : Position) (hx : x ∈ t) : x.val ≠ (-x).val := by
    intro he
    have h := neg_eq_iff_add_eq_zero.mp ((ZMod.val_injective 256 he).symm)
    rcases half_or_zero h with he | he
    · exact hz (he ▸ hx)
    · exact hh (he ▸ hx)
  have e : #(t.filter p) = #(t.filter fun x => ¬p x) := by
    refine card_bij (fun x _ => -x) ?_ (fun _ _ _ _ he => neg_injective he) ?_
    · intro x hx
      obtain ⟨hx, hp⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hn _ hx, by simpa [p] using not_lt.mpr (le_of_lt hp)⟩
    · intro x hx
      obtain ⟨hx, hp⟩ := mem_filter.mp hx
      refine ⟨-x, mem_filter.mpr ⟨hn _ hx, ?_⟩, neg_neg _⟩
      have : (-x).val < x.val := lt_of_le_of_ne (le_of_not_gt hp) (hne _ hx).symm
      simpa [p] using this
  have h := card_filter_add_card_filter_not (s := t) p
  exact ⟨#(t.filter p), by omega⟩

theorem count (hs : #s = 31) (hn : ∀ a ∈ s, a + 128 ∉ s) (d : ℕ)
    (hpos : 0 < d) (hd : d ≤ 30) :
    #((closeShifts s d).erase 0) ≤ min 254 (2 * (465 / ∑ i ∈ range 31, i / d)) := by
  let t := (closeShifts s d).erase 0
  have hz : 0 ∉ t := notMem_erase _ _
  have hh : 128 ∉ t := by
    intro ha
    have h := mem_close.mp (mem_erase.mp ha).2
    have he : lost s 128 = s := filter_true_of_mem hn
    rw [he, hs] at h
    omega
  have hneg (x : Position) (hx : x ∈ t) : -x ∈ t := by
    obtain ⟨hx, ha⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨neg_ne_zero.mpr hx, mem_close.mpr
      ((reflected s x).trans_le (mem_close.mp ha))⟩
  refine le_min ?_ ?_
  · have hsub : t ⊆ (univ.erase 0).erase 128 := fun x hx =>
      mem_erase.mpr ⟨fun h => hh (h ▸ hx), mem_erase.mpr ⟨fun h => hz (h ▸ hx), mem_univ _⟩⟩
    have h : (128 : Position) ∈ univ.erase 0 := mem_erase.mpr ⟨by decide, mem_univ _⟩
    apply (card_le_card hsub).trans
    rw [card_erase_of_mem h, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  · obtain ⟨n, hn'⟩ := paired t hz hh hneg
    have h := overlap_bound hs hn d
    rw [← card_erase_of_mem (zero_close s d), hn', mul_comm, mul_assoc] at h
    have hg : 0 < ∑ i ∈ range 31, i / d := by
      have hj := single_le_sum (f := fun i => i / d) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (show d < 31 by omega))
      rw [Nat.div_self hpos] at hj
      exact hj
    rw [hn']
    exact Nat.mul_le_mul_left 2 ((Nat.le_div_iff_mul_le hg).mpr (by omega))

end AkitaOriginal.Stock.SignedLag
