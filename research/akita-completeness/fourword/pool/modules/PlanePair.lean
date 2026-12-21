import Statement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

namespace FourWord.RouteA

variable {F : Type} [Field F]

def J (x : Side F) : Side F :=
  ![x 1 - x 3, x 0 + x 2, x 1 + x 3, x 2 - x 0]

theorem J_sq (x : Side F) : J (J x) = (2 : F) • x := by
  funext i
  fin_cases i <;> simp [J] <;> ring

def Live (P : Submodule F (Side F)) (i : Fin 4) : Prop :=
  ∃ x ∈ P, x i ≠ 0

def Full (P : Submodule F (Side F)) (i j : Fin 4) : Prop :=
  ∀ a b : F, ∃ x ∈ P, x i = a ∧ x j = b

def Pair (P : Submodule F (Side F)) (i j : Fin 4) : Prop :=
  ∀ a b : F, ∃ x ∈ P, (Live P i → x i = a) ∧ (Live P j → x j = b)

variable {P : Submodule F (Side F)} {i j : Fin 4}

theorem Full.swap (h : Full P i j) : Full P j i := by
  intro a b
  obtain ⟨x, hx, hj, hi⟩ := h b a
  exact ⟨x, hx, hi, hj⟩

theorem Full.pair (h : Full P i j) : Pair P i j := by
  intro a b
  obtain ⟨x, hx, hi, hj⟩ := h a b
  exact ⟨x, hx, fun _ => hi, fun _ => hj⟩

theorem Live.realize (hi : Live P i) (a : F) : ∃ x ∈ P, x i = a := by
  obtain ⟨x, hx, hi⟩ := hi
  exact ⟨(a / x i) • x, P.smul_mem _ hx, by simp [hi]⟩

theorem vanish_of_deficient (hi : Live P i) (h : ¬ Full P i j)
    {x : Side F} (hx : x ∈ P) (hxi : x i = 0) : x j = 0 := by
  by_contra hj
  apply h
  intro a b
  obtain ⟨y, hy, hyi⟩ := hi.realize a
  refine ⟨y + ((b - y j) / x j) • x, P.add_mem hy (P.smul_mem _ hx), ?_, ?_⟩
  · simp [hxi, hyi]
  · simp [hj]

theorem live_kernel (ns : ∀ a : F, a ^ 2 ≠ 2)
    (stable : ∀ x ∈ P, J x ∈ P) (hi : Live P i) :
    ∃ z ∈ P, z i = 0 ∧ z ≠ 0 := by
  obtain ⟨x, hx, hxi⟩ := hi.realize 1
  let a := J x i
  refine ⟨J x - a • x, P.sub_mem (stable x hx) (P.smul_mem _ hx), by simp [hxi, a], ?_⟩
  intro he
  have ev := sub_eq_zero.mp he
  have lin : J (a • x) = a • J x := by
    funext k
    fin_cases k <;> simp [J] <;> ring
  have e := J_sq x
  rw [ev, lin, ev] at e
  apply ns a
  simpa [pow_two, hxi] using congrFun e i

theorem adjacent_pair (ns : ∀ a : F, a ^ 2 ≠ 2)
    (stable : ∀ x ∈ P, J x ∈ P) {k l : Fin 4}
    (cover : ∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l)
    (hik : ¬ Full P i k) (hjl : ¬ Full P j l) : Pair P i j := by
  by_cases hi : Live P i
  · by_cases hj : Live P j
    · suffices Full P i j from this.pair
      by_contra h
      obtain ⟨z, hz, zi, ne⟩ := live_kernel ns stable hi
      have zj := vanish_of_deficient hi h hz zi
      have zk := vanish_of_deficient hi hik hz zi
      have zl := vanish_of_deficient hj hjl hz zj
      apply ne
      funext t
      rcases cover t with rfl | rfl | rfl | rfl
      · exact zi
      · exact zj
      · exact zk
      · exact zl
    · intro a b
      obtain ⟨x, hx, hxi⟩ := hi.realize a
      exact ⟨x, hx, fun _ => hxi, fun live => (hj live).elim⟩
  · intro a b
    by_cases hj : Live P j
    · obtain ⟨x, hx, hxj⟩ := hj.realize b
      exact ⟨x, hx, fun live => (hi live).elim, fun _ => hxj⟩
    · exact ⟨0, P.zero_mem, fun live => (hi live).elim, fun live => (hj live).elim⟩

theorem split_side (ns : ∀ a : F, a ^ 2 ≠ 2)
    (stable : ∀ x ∈ P, J x ∈ P) :
    (Full P 0 2 ∧ Full P 1 3) ∨ (Pair P 0 1 ∧ Pair P 2 3) := by
  have two : (2 : F) ≠ 0 := by
    intro he
    apply ns 0
    rw [he]
    simp
  by_cases h : Full P 0 2
  · refine Or.inl ⟨h, ?_⟩
    intro a b
    obtain ⟨x, hx, hx0, hx2⟩ := h ((a - b) / 2) ((a + b) / 2)
    refine ⟨J x, stable x hx, ?_, ?_⟩ <;> simp [J, hx0, hx2] <;> field_simp <;> ring
  have odd : ¬ Full P 1 3 := by
    intro hodd
    apply h
    intro a b
    obtain ⟨x, hx, hx1, hx3⟩ := hodd ((a + b) / 2) ((b - a) / 2)
    refine ⟨J x, stable x hx, ?_, ?_⟩ <;> simp [J, hx1, hx3] <;> field_simp <;> ring
  exact Or.inr ⟨adjacent_pair ns stable (by decide) h odd,
    adjacent_pair ns stable (k := 0) (l := 1) (by decide)
      (fun f => h f.swap) (fun f => odd f.swap)⟩

end FourWord.RouteA
