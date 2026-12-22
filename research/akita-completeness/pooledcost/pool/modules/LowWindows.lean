import Pool.OccupiedColumns
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.FinCases

namespace PooledCost.LowWindows

open Finset

def run (i : ℕ) : Finset ℕ := (range 11).image fun u => (i + 3*u) % 32

def window (r : Fin 4) : Finset ℕ := (range 8).image fun j => (28 + 8*r.val + j) % 32

def groups (i : ℕ) (a : Finset (Fin 4)) := run i ∪ a.biUnion window

def low (p : ℕ × ℕ) := (3 * (16 * p.1 + p.2)) % 512

def positions (i : ℕ) (a : Finset (Fin 4)) := ((groups i a) ×ˢ range 16).image low

theorem run_index (i u k : ℕ) :
    (3 * (48*((16768 + 11*i + u) % 256) + k)) % 512 =
      low ((i + 3*u) % 32, k) := by
  simp only [low]
  omega

theorem window_index (r j k : ℕ) :
    (3 * (15808 + 128*r + 16*j + k)) % 512 =
      low ((28 + 8*(r%4) + j) % 32, k) := by
  simp only [low]
  omega

theorem size_run (i : ℕ) : (run i).card = 11 := by
  unfold run
  rw [card_image_of_injOn, card_range]
  intro u hu v hv he
  simp only [mem_coe, mem_range] at hu hv
  dsimp at he
  omega

theorem size_window (r : Fin 4) : (window r).card = 8 := by
  unfold window
  rw [card_image_of_injOn, card_range]
  intro u hu v hv he
  simp only [mem_coe, mem_range] at hu hv
  dsimp at he
  omega

theorem shifted : ∀ d : Fin 32,
    ((range 11).filter fun u => (d.val + 3*u) % 32 < 8).card ≤ 3 := by
  intro d
  fin_cases d <;> decide

theorem overlap (i : ℕ) (r : Fin 4) : (run i ∩ window r).card ≤ 3 := by
  let d : Fin 32 := ⟨(i + 36 - 8*r.val)%32, by omega⟩
  refine le_trans (b := (((range 11).filter fun u => (d.val + 3*u) % 32 < 8).image
    fun u => (i+3*u)%32).card) (card_le_card ?_) (card_image_le.trans (shifted d))
  intro x hx
  obtain ⟨hr,hw⟩ := mem_inter.mp hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
  obtain ⟨j,hj,he⟩ := mem_image.mp hw
  refine mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, ?_⟩, rfl⟩
  simp only [mem_range] at hj
  dsimp [d] at *
  omega

theorem distinct (r s : Fin 4) (x : ℕ) (hr : x ∈ window r) (hs : x ∈ window s) : r = s := by
  obtain ⟨i,hi,h⟩ := mem_image.mp hr
  obtain ⟨j,hj,k⟩ := mem_image.mp hs
  simp only [mem_range] at hi hj
  omega

theorem group_floor (i : ℕ) (a : Finset (Fin 4)) : 11 + 5*a.card ≤ (groups i a).card := by
  induction a using Finset.induction_on with
  | empty => simp [groups, size_run]
  | @insert r a hr ih =>
    have h : groups i (insert r a) = groups i a ∪ window r := by
      simp [groups, biUnion_insert, union_comm, union_left_comm, union_assoc]
    have hsub : groups i a ∩ window r ⊆ run i ∩ window r := by
      intro x hx
      obtain ⟨h1,h2⟩ := mem_inter.mp hx
      refine mem_inter.mpr ⟨?_,h2⟩
      rcases mem_union.mp h1 with ha | ha
      · exact ha
      · obtain ⟨s,hs,hw⟩ := mem_biUnion.mp ha
        exact (hr ((distinct s r x hw h2) ▸ hs)).elim
    have htotal := card_union_add_card_inter (groups i a) (window r)
    have hcap := (card_le_card hsub).trans (overlap i r)
    rw [h, card_insert_of_notMem hr]
    rw [size_window] at htotal
    omega

theorem group_bound (i : ℕ) (a : Finset (Fin 4)) (x : ℕ) (h : x ∈ groups i a) : x < 32 := by
  rcases mem_union.mp h with hx | hx
  · obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact Nat.mod_lt _ (by decide)
  · obtain ⟨r,_,hw⟩ := mem_biUnion.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw
    exact Nat.mod_lt _ (by decide)

theorem window_floor (i : ℕ) (a : Finset (Fin 4)) : 8*a.card ≤ (groups i a).card := by
  have hp : (↑a : Set (Fin 4)).PairwiseDisjoint window := by
    intro r _ s _ hrs
    exact disjoint_left.mpr fun x hx hy => hrs (distinct r s x hx hy)
  have h : (a.biUnion window).card = 8*a.card := by
    rw [card_biUnion hp]
    simp [size_window, Nat.mul_comm]
  rw [← h]
  exact card_le_card subset_union_right

theorem count (i : ℕ) (a : Finset (Fin 4)) :
    max (176 + 80*a.card) (128*a.card) ≤ (positions i a).card := by
  have inj : Set.InjOn low (↑((groups i a) ×ˢ range 16)) := by
    intro p hp q hq h
    obtain ⟨hp1,hp2⟩ := mem_product.mp hp
    obtain ⟨hq1,hq2⟩ := mem_product.mp hq
    have p1 := group_bound i a p.1 hp1
    have q1 := group_bound i a q.1 hq1
    have p2 := mem_range.mp hp2
    have q2 := mem_range.mp hq2
    have hh := congrArg (fun z => (171*z)%512) h
    dsimp [low] at hh
    have inv (z : ℕ) (hz : z < 512) : 171*(3*z%512)%512 = z := by
      rw [Nat.mul_mod_mod, ← Nat.mul_assoc]
      change 513*z%512 = z
      rw [Nat.mul_mod, Nat.mod_eq_of_lt hz, show 513 % 512 = 1 by decide, one_mul,
        Nat.mod_eq_of_lt hz]
    rw [inv _ (by omega), inv _ (by omega)] at hh
    apply Prod.ext <;> omega
  unfold positions
  rw [card_image_of_injOn inj, card_product, card_range]
  have hw := window_floor i a
  have := group_floor i a
  omega

theorem floor (i : ℕ) (a : Finset (Fin 4)) (ha : a.Nonempty) :
    256 ≤ (positions i a).card := by
  have := card_pos.mpr ha
  exact le_trans (by omega) (count i a)

end PooledCost.LowWindows
