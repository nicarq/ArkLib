import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = Path(os.environ.get("ARKLIB_ROOT", HERE.parents[2])).resolve()
sys.path.insert(0, str(ROOT / "research/akita-completeness"))
from leanpool.driver import Judge

PIN = "4f2249ca7296846e7d8a47400dbe9abebf68b3729e5f29e35b12e4f54d751e96"
TARGETS = {
    "Physical.prime": "Nat.Prime 4294967197",
    "Physical.nonsquare": "∀ x : ZMod 4294967197, x ^ 2 ≠ 2",
    "Orbit.turn_mem": (
        "∀ {F : Type} [Field F] (s : Vertices F) {x : Slice F}, "
        "x ∈ space s → turn x ∈ space s"
    ),
    "Orbit.four_le_finrank": (
        "∀ {F : Type} [Field F], (∀ x : F, x ^ 2 ≠ 2) → "
        "∀ s : Vertices F, space s ≠ ⊥ → 4 ≤ Module.finrank F (space s)"
    ),
    "RouteA.bound_4": "Goal 4",
    "RouteB.bound_4": "Goal 4",
}
FINAL = {
    "Sorting.diagonal_bound": (
        "∀ {k : ℕ} (F : (Fin k → ℕ) → ℚ), "
        "(∀ (x : Fin k → ℕ) (σ : Equiv.Perm (Fin k)), F (x ∘ σ) = F x) → "
        "(∀ x y, F x + F y ≤ F (x ⊓ y) + F (x ⊔ y)) → "
        "∀ x : Fin k → ℕ, (k : ℚ) * F x ≤ ∑ i, F (fun _ => x i)"
    ),
    "Hinge.comparison": (
        "∀ {k : ℕ} {Ω : Type*} [Fintype Ω] (p : Ω → ℚ) (R : ℕ → Ω → ℚ) "
        "(upper : ℕ → ℚ) (t ρ ε : ℚ), (∀ w, 0 ≤ p w) → "
        "(∀ w, Monotone fun n => R n w) → 0 ≤ ρ → 0 ≤ ε → ∀ x : Fin k → ℕ, "
        "ρ * (∑ w : Fin k → Ω, (∏ i, p (w i)) * max (∑ i, (R (x i) (w i) - t)) 0) + "
        "ε * max (∑ i, (upper (x i) - t)) 0 ≤ "
        "∑ i, (ρ * Hinge.iid p R t (fun _ : Fin k => x i) + ε * max (upper (x i) - t) 0)"
    ),
    "Hinge.weighted_comparison": (
        "∀ {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] (p : Ω → ℚ) "
        "(R : ℕ → Ω → ℚ) (upper : ℕ → ℚ) (t ρ ε : ℚ) (x : ι → ℕ) (w : ι → ℚ) (k : ℕ) (b : ℚ), "
        "(∀ a, 0 ≤ p a) → (∑ a, p a = 1) → (∀ a, Monotone fun n => R n a) → "
        "0 ≤ ρ → 0 ≤ ε → 0 < k → k ≤ Fintype.card ι → 0 ≤ b → "
        "(∀ j, 0 ≤ w j ∧ w j ≤ b) → (∑ j, w j = k * b) → "
        "ρ * (∑ z : ι → Ω, (∏ j, p (z j)) * max (∑ j, w j * (R (x j) (z j) - t)) 0) + "
        "ε * max (∑ j, w j * (upper (x j) - t)) 0 ≤ "
        "∑ j, w j * (ρ * Hinge.iid p R t (fun _ : Fin k => x j) + ε * max (upper (x j) - t) 0)"
    ),
    "Weights.hinge": (
        "∀ {ι α : Type} [Fintype ι] [Fintype α] (w c : ι → ℚ) (x : α → ι → ℚ) "
        "(p : α → ℚ) (k : ℕ) (b : ℚ), 0 < k → k ≤ Fintype.card ι → 0 ≤ b → "
        "(∀ j, 0 ≤ w j ∧ w j ≤ b) → (∑ j, w j = k * b) → (∀ i, 0 ≤ p i) → "
        "(∀ s : Finset ι, s.card = k → ∑ i, p i * max (∑ j ∈ s, x i j) 0 ≤ ∑ j ∈ s, c j) → "
        "∑ i, p i * max (∑ j, w j * x i j) 0 ≤ ∑ j, w j * c j"
    ),
    "Price.test": (
        "∀ {G D : Type} [AddCommGroup G] [Fintype G] [Fintype D] "
        "(e : G ↪ D) (p f : G → ℚ) (g : D → ℚ) (M : ℚ), "
        "Fintype.card G ≤ 4294967197 ^ 4 → "
        "(Fintype.card D : ℚ) ≤ Price.ratio * Fintype.card G → "
        "(∑ i, p i) = 1 → "
        "(∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖∑ i, (p i : ℂ) * ψ i‖ ≤ (Price.bias : ℝ)) → "
        "(∀ i, 0 ≤ f i ∧ f i ≤ M) → (∀ i, f i ≤ g (e i)) → (∀ j, 0 ≤ g j) → "
        "(∑ i, p i * f i) ≤ Price.ratio * ((∑ j, g j) / Fintype.card D) + Price.error * M"
    ),
    "Price.sizes": (
        "∀ k : ℕ, k ≤ 4 → 4294967197 ^ k ≤ (4294967197 : ℕ) ^ 4 ∧ "
        "((2 ^ 32 : ℕ) ^ k : ℚ) ≤ Price.ratio * ((4294967197 ^ k : ℕ) : ℚ)"
    ),
    "Energy.block": (
        "∀ s : Fin 1024 → Fin 128 → Energy.PrimeField, "
        "∃ c : Energy.Colors, Energy.ValidParts s c ∧ "
        "∀ (d : Fin 128 → Energy.Planes) (f : Energy.Planes → ℚ), "
        "ConvexOn ℚ Set.univ f → f (Energy.total d) ≤ "
        "∑ b : Energy.Part, Energy.share b * f (Energy.subtotal c d b)"
    ),
    "Inductive.bound_3": "Goal 3",
    "Referee.bound_2": "Goal 2",
    "Physical.actual": (
        "∀ (s : Fin 1024 → Fin 128 → ZMod 4294967197) (a : Fin 16), "
        "let _ : Fact (Nat.Prime 4294967197) := ⟨Physical.prime⟩; "
        "∃ c : FourWord.Position → Fin 2, ∀ r : Fin 2, "
        "(Finset.univ.filter fun p => c p = r).card = 4 ∧ "
        "Free (space (extract s a)) (fun p => c p = r)"
    ),
    "Physical.physical_lower": (
        "∀ s : Fin 1024 → Fin 128 → ZMod 4294967197, "
        "let _ : Fact (Nat.Prime 4294967197) := ⟨Physical.prime⟩; "
        "extract s 2 = Isolated.line (fun i => s i 66) → "
        "s 0 66 = 0 → s 32 66 = -3 → ¬ Split (space (extract s 2)) 1"
    ),
    "Together.bound_2": "Goal 2",
    "Isolated.impossible_1": "¬ Goal 1",
    "Referee.threshold": "∀ (k : ℕ), Goal k ↔ 2 ≤ k",
}
judge = Judge(HERE, "FourWord", PIN, TARGETS, FINAL, "Fewest equal parts", 2)
main = judge.main

if __name__ == "__main__":
    main()
