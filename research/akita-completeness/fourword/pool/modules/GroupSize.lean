import Pool.Inductive

namespace FourWord.Referee

theorem monotone {k l : ℕ} (hk : Goal k) (kl : k ≤ l) : Goal l := by
  intro K inst h s
  obtain ⟨n, hn, nk, c, hc⟩ := hk h s
  exact ⟨n, hn, nk.trans kl, c, hc⟩

theorem bound_2 : Goal 2 := by
  intro K inst h s
  obtain ⟨n, hn, nk, c, hc⟩ := Inductive.bound_3 h s
  refine ⟨n, hn, ?_, c, hc⟩
  have mul := (hc ⟨0, hn⟩).1
  by_contra! bad
  have h3 : n = 3 := by omega
  subst n
  omega

theorem allowed {F : Type} [Field F] {W : Submodule F (Slice F)} (hs : Split W 2) :
    ∃ c : Position → Fin 2, ∀ r : Fin 2,
      (Finset.univ.filter fun p => c p = r).card = 4 ∧ Free W (fun p => c p = r) := by
  obtain ⟨n, hn, nk, c, hc⟩ := hs
  rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
  · refine ⟨Inductive.sideLabel, ?_⟩
    intro r
    constructor
    · fin_cases r <;> decide
    intro t
    obtain ⟨x, hx, agree⟩ := (hc 0).2 t
    exact ⟨x, hx, fun p _ => agree p (Subsingleton.elim _ _)⟩
  · refine ⟨c, fun r => ⟨?_, (hc r).2⟩⟩
    have count := (hc r).1
    omega

end FourWord.Referee
