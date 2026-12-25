namespace AkitaOffset

namespace C1

open OffsetDigit Enc

/-! ## The packing map at a vertex, and the shift of the ring product -/

theorem itePos {α : Type*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem iteNeg {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-- The first logical digit that committed coordinate `p` reads. -/
def a1 (p : Fin 128) : Fin 128 :=
  ⟨(if p.val < 16 then 4 * p.val else if p.val < 64 then 4 * (p.val % 16) + p.val / 16
      else if p.val < 80 then 4 * (p.val - 48) else 4 * (p.val % 16) + (8 - p.val / 16)) % 128,
    Nat.mod_lt _ (by norm_num)⟩

/-- The second logical digit that committed coordinate `p` reads, when it reads two. -/
def a2 (p : Fin 128) : Fin 128 :=
  ⟨(if p.val < 16 then 4 * p.val + 1
      else if p.val < 64 then 4 * (p.val % 16 + 16) + (4 - p.val / 16)
      else if p.val < 80 then 4 * (p.val - 48) + 1
      else 4 * (p.val % 16 + 16) + (p.val / 16 - 4)) % 128,
    Nat.mod_lt _ (by norm_num)⟩

def e1 (p : Fin 128) : ℤ := if 80 ≤ p.val then -1 else 1

def e2 (p : Fin 128) : ℤ := if p.val < 16 ∨ (64 ≤ p.val ∧ p.val < 80) then 0 else 1

/-- The committed coordinate that reads the same two digits as `p` with the other sign pattern
(`orbit.md`: "the conjugate pair"). -/
def th (p : Fin 128) : Fin 128 :=
  ⟨(if 16 ≤ p.val ∧ p.val < 64 ∨ 80 ≤ p.val then p.val % 16 + 16 * (8 - p.val / 16)
      else p.val) % 128, Nat.mod_lt _ (by norm_num)⟩

theorem pc_two : ∀ a p : Fin 128,
    pc a p = (if a = a1 p then e1 p else 0) + (if a = a2 p then e2 p else 0) := by
  decide +kernel

theorem pair_geo : ∀ p : Fin 128, th (th p) = p ∧ a1 (th p) = a1 p ∧ a2 (th p) = a2 p ∧
    (e2 p = 0 → th p = p ∧ uvec p = 1 ∧ e1 p = 1) ∧
    (e2 p ≠ 0 → e2 p = 1 ∧ e2 (th p) = 1 ∧ e1 (th p) = -e1 p ∧ (e1 p = 1 ∨ e1 p = -1) ∧
      ((uvec p = 2 ∧ uvec (th p) = 0) ∨ (uvec p = 0 ∧ uvec (th p) = 2))) := by
  decide +kernel

theorem pack_two (l : Fin 128 → ℤ) (p : Fin 128) :
    pack l p = e1 p * l (a1 p) + e2 p * l (a2 p) := by
  rw [pack_eq]
  simp only [pc_two, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    ↓reduceIte]

theorem vert_aux {e x y : ℤ} (he : e = 1 ∨ e = -1) (hx : x = 16 ∨ x = -16)
    (hy : y = 16 ∨ y = -16) :
    (|e * x + y| = 32 ∧ -e * x + y = 0) ∨ (e * x + y = 0 ∧ |-e * x + y| = 32) := by
  rcases he with rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

/-- At a vertex `l ∈ {±16}^128` the committed cell is `16 uZ` up to a permutation and signs. -/
theorem pack_vertex (l : Fin 128 → ℤ) (hl : ∀ n, l n = 16 ∨ l n = -16) :
    ∃ π : Equiv.Perm (Fin 128), ∀ p, |pack l p| = 16 * uZ (π p) := by
  have key : ∀ p, e2 p ≠ 0 →
      (|pack l p| = 32 ∧ pack l (th p) = 0) ∨ (pack l p = 0 ∧ |pack l (th p)| = 32) := by
    intro p hp
    obtain ⟨-, h1, h2, -, h3⟩ := pair_geo p
    obtain ⟨h4, h5, h6, h7, -⟩ := h3 hp
    rw [pack_two l p, pack_two l (th p), h1, h2, h4, h5, h6, one_mul]
    exact vert_aux h7 (hl _) (hl _)
  let f : Fin 128 → Fin 128 := fun p =>
    if e2 p ≠ 0 ∧ (pack l p = 0 ↔ uvec p = 2) then th p else p
  have hf : Function.Involutive f := by
    intro p
    by_cases hp : e2 p ≠ 0 ∧ (pack l p = 0 ↔ uvec p = 2)
    · obtain ⟨h0, -, -, -, h3⟩ := pair_geo p
      obtain ⟨-, h5, -, -, h8⟩ := h3 hp.1
      have hq : e2 (th p) ≠ 0 ∧ (pack l (th p) = 0 ↔ uvec (th p) = 2) := by
        refine ⟨by rw [h5]; norm_num, ?_⟩
        rcases key p hp.1 with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases h8 with ⟨u1, u2⟩ | ⟨u1, u2⟩
        · have := hp.2.2 u1
          rw [this] at k1
          norm_num at k1
        · simp [k2, u2]
        · rw [k1, u1] at hp
          rw [u2]
          have : pack l (th p) ≠ 0 := fun h => by
            rw [h] at k2
            norm_num at k2
          simp [this]
        · have := hp.2.1 k1
          omega
      show f (f p) = p
      have e : f p = th p := itePos hp _ _
      rw [e]
      show (if e2 (th p) ≠ 0 ∧ (pack l (th p) = 0 ↔ uvec (th p) = 2) then th (th p) else th p) = p
      rw [itePos hq _ _, h0]
    · show f (f p) = p
      have e : f p = p := iteNeg hp _ _
      rw [e, e]
  refine ⟨hf.toPerm f, fun p => ?_⟩
  show |pack l p| = 16 * uZ (f p)
  unfold uZ
  obtain ⟨-, -, -, h2, h3⟩ := pair_geo p
  by_cases h0 : e2 p = 0
  · obtain ⟨-, hu, he⟩ := h2 h0
    have e : f p = p := iteNeg (fun h => h.1 h0) _ _
    rw [e, hu, pack_two, h0, he]
    rcases hl (a1 p) with h | h <;> rw [h] <;> norm_num
  · obtain ⟨-, -, -, -, h8⟩ := h3 h0
    by_cases hp : e2 p ≠ 0 ∧ (pack l p = 0 ↔ uvec p = 2)
    · have e : f p = th p := itePos hp _ _
      rw [e]
      rcases key p h0 with ⟨k1, -⟩ | ⟨k1, -⟩ <;> rcases h8 with ⟨u1, u2⟩ | ⟨u1, u2⟩
      · have := hp.2.2 u1
        rw [this] at k1
        norm_num at k1
      · rw [k1, u2]
        norm_num
      · rw [k1, u2]
        norm_num
      · have := hp.2.1 k1
        omega
    · have e : f p = p := iteNeg hp _ _
      rw [e]
      rcases key p h0 with ⟨k1, -⟩ | ⟨k1, -⟩ <;> rcases h8 with ⟨u1, u2⟩ | ⟨u1, u2⟩
      · rw [k1, u1]
        norm_num
      · exact absurd ⟨h0, fun h => by rw [h] at k1; norm_num at k1, fun h => by omega⟩ hp
      · exact absurd ⟨h0, fun _ => u1, fun _ => k1⟩ hp
      · rw [k1, u1]
        norm_num

end C1

end AkitaOffset
