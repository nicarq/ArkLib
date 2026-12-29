import ShellAverage

open Finset AkitaFilter

namespace AkitaOriginal.Stock.Incidence
variable {d : ℕ}

abbrev Word (d : ℕ) := Fin d → ℤ

def supp (a : Word d) : Finset (Fin d) := univ.filter fun i => a i ≠ 0

@[simp] theorem mem_supp (a : Word d) (i : Fin d) : i ∈ supp a ↔ a i ≠ 0 := by simp [supp]

def fresh [NeZero d] (a : Word d) (t : ℕ) :=
  (shell d t).filter fun b => Disjoint (supp a) (supp b)

theorem mem_fresh [NeZero d] {a b : Word d} {t : ℕ} :
    b ∈ fresh a t ↔ IsShell t b ∧ Disjoint (supp a) (supp b) := by
  rw [fresh, mem_filter, mem_shell]

private theorem support_count [NeZero d] (T : Finset (Fin d)) (t : ℕ) (ht : T.card = t) :
    #((shell d t).filter fun b => supp b = T) = 2 ^ t := by
  have he : ((shell d t).filter fun b => supp b = T) =
      Fintype.piFinset fun i => if i ∈ T then ({1,-1} : Finset ℤ) else {0} := by
    ext b
    rw [mem_filter, mem_shell, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hb,rfl⟩ i
      rcases hb.1 i with h | h | h <;> simp [h]
    · intro h
      have hs : supp b = T := by
        ext i
        have hh := h i
        by_cases hi : i ∈ T
        · simp [hi] at hh
          rcases hh with h | h <;> simp [hi,h]
        · simp [hi] at hh
          simp [hi,hh]
      refine ⟨⟨fun i => ?_, show (supp b).card = t by rw [hs, ht]⟩, hs⟩
      have hh := h i
      by_cases hi : i ∈ T
      · exact Or.inr (by simpa [hi] using hh)
      · exact Or.inl (by simpa [hi] using hh)
  rw [he, card_piFinset_ite, ht]
  simp

theorem fresh_card [NeZero d] {a : Word d} {h : ℕ} (ha : IsShell h a) (t : ℕ) :
    (fresh a t).card = (d-h).choose t * 2 ^ t := by
  have hm : Set.MapsTo (supp (d := d)) (fresh a t) (powersetCard t (supp a)ᶜ) := by
    intro b hb
    obtain ⟨hs,hd⟩ := mem_fresh.mp hb
    exact mem_powersetCard.mpr ⟨fun i hi =>
      mem_compl.mpr (fun hmem => disjoint_left.mp hd hmem hi), hs.2⟩
  rw [card_eq_sum_card_fiberwise hm]
  have hf (T : Finset (Fin d)) (ht : T ∈ powersetCard t (supp a)ᶜ) :
      #((fresh a t).filter fun b => supp b = T) = 2 ^ t := by
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp ht
    rw [← support_count T t hcard]
    apply congrArg Finset.card
    ext b
    rw [mem_filter, mem_fresh, mem_filter, mem_shell]
    refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    exact disjoint_left.mpr fun i hi hi' => mem_compl.mp (hsub (h.2 ▸ hi')) hi
  rw [sum_congr rfl hf, sum_const, card_powersetCard, card_compl, Fintype.card_fin,
    show (supp a).card = h from ha.2, smul_eq_mul]

private def takePart (a : Word d) (T : Finset (Fin d)) : Word d :=
  fun i => if i ∈ T then a i else 0

private theorem supp_takePart (a : Word d) (T : Finset (Fin d)) :
    supp (takePart a T) = supp a ∩ T := by
  ext i
  by_cases h : i ∈ T <;> simp [takePart, h]

private theorem takePart_shell {n : ℕ} {a : Word d} (ha : IsShell n a)
    (T : Finset (Fin d)) : IsShell #(supp a ∩ T) (takePart a T) := by
  refine ⟨fun i => ?_, congrArg Finset.card (supp_takePart a T)⟩
  by_cases h : i ∈ T
  · simpa [takePart, h] using ha.1 i
  · simp [takePart, h]

private theorem sum_shell [NeZero d] {h t : ℕ} {a b : Word d}
    (ha : IsShell h a) (hb : b ∈ fresh a t) : IsShell (h+t) (a+b) := by
  obtain ⟨hb, hd⟩ := mem_fresh.mp hb
  have hz (i : Fin d) : a i = 0 ∨ b i = 0 := by
    by_cases h : a i = 0
    · exact Or.inl h
    · exact Or.inr (by simpa using disjoint_left.mp hd (mem_supp _ _ |>.mpr h))
  have hu : supp (a+b) = supp a ∪ supp b := by
    ext i
    rcases hz i with h | h <;> simp [h]
  refine ⟨fun i => ?_, ?_⟩
  case refine_2 =>
    change (supp (a+b)).card = h+t
    rw [hu, card_union_of_disjoint hd]
    exact congrArg₂ (· + ·) ha.2 hb.2
  rcases hz i with h | h
  · simpa [h] using hb.1 i
  · simpa [h] using ha.1 i

theorem sum_split [NeZero d] (h t : ℕ) (f : Word d → ℝ) :
    ∑ a ∈ shell d h, ∑ b ∈ fresh a t, f (a+b) =
      ((h+t).choose t : ℝ) * ∑ c ∈ shell d (h+t), f c := by
  have he (c : Word d) (hc : c ∈ shell d (h+t)) :
      ∑ _T ∈ powersetCard t (supp c), f c = ((h+t).choose t : ℝ) * f c := by
    rw [sum_const, card_powersetCard, show (supp c).card = h+t from (mem_shell.mp hc).2, nsmul_eq_mul]
  rw [mul_sum, ← sum_congr rfl he, sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1+p.2, supp p.2⟩)
    (fun p _ => ⟨takePart p.1 p.2ᶜ, takePart p.1 p.2⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_sigma.mp hab
    refine mem_sigma.mpr ⟨mem_shell.mpr (sum_shell (mem_shell.mp ha) hb),
      mem_powersetCard.mpr ⟨?_, (mem_fresh.mp hb).1.2⟩⟩
    intro i hi
    have hzero : a i = 0 := by simpa using disjoint_left.mp (mem_fresh.mp hb).2.symm hi
    simpa [hzero] using hi
  · rintro ⟨a,T⟩ haT
    obtain ⟨ha,hT⟩ := mem_sigma.mp haT
    obtain ⟨ht,ht'⟩ := mem_powersetCard.mp hT
    have hc := mem_shell.mp ha
    have he₁ : #(supp a ∩ Tᶜ) = h := by
      rw [← sdiff_eq_inter_compl, card_sdiff_of_subset ht, ht',
        show (supp a).card = h+t from hc.2]
      omega
    have he₂ : #(supp a ∩ T) = t := by rw [inter_eq_right.mpr ht, ht']
    refine mem_sigma.mpr ⟨mem_shell.mpr (he₁ ▸ takePart_shell hc Tᶜ),
      mem_fresh.mpr ⟨he₂ ▸ takePart_shell hc T, ?_⟩⟩
    rw [supp_takePart, supp_takePart]
    exact disjoint_left.mpr fun _ h h' => mem_compl.mp (mem_inter.mp h).2 (mem_inter.mp h').2
  · rintro ⟨a,b⟩ hab
    have hd := (mem_fresh.mp (mem_sigma.mp hab).2).2
    have hu : takePart (a+b) (supp b)ᶜ = a ∧ takePart (a+b) (supp b) = b := by
      constructor <;> funext i
      all_goals
        by_cases h : i ∈ supp b
        · have hz : a i = 0 := by simpa using disjoint_left.mp hd.symm h
          simp only [takePart, mem_compl, h, not_true, ↓reduceIte, Pi.add_apply, hz, zero_add]
        · have hz : b i = 0 := by simpa using h
          simp [takePart, hz]
    exact congrArg₂ (fun a b => Sigma.mk (β := fun _ : Word d => Word d) a b) hu.1 hu.2
  · rintro ⟨a,T⟩ haT
    have ht := (mem_powersetCard.mp (mem_sigma.mp haT).2).1
    have h1 : takePart a Tᶜ + takePart a T = a := by
      funext i
      by_cases h : i ∈ T <;> simp [takePart, h]
    have h2 : supp (takePart a T) = T := by rw [supp_takePart, inter_eq_right.mpr ht]
    exact congrArg₂ (fun a T => Sigma.mk (β := fun _ : Word d => Finset (Fin d)) a T) h1 h2

variable [NeZero d]

theorem sum_swap (h t : ℕ) (f : Word d → ℝ) :
    ∑ a ∈ shell d h, ∑ b ∈ fresh a t, f b =
      (((d-t).choose h * 2^h : ℕ) : ℝ) * ∑ b ∈ shell d t, f b := by
  simp only [fresh, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have he : ((shell d h).filter fun a => Disjoint (supp a) (supp b)) = fresh b h := by
    ext a
    simp only [fresh, mem_filter, disjoint_comm]
  rw [he, fresh_card (mem_shell.mp hb)]

theorem split_count (h t : ℕ) :
    ((h+t).choose t : ℝ) * #(shell d (h+t)) =
      #(shell d h) * (((d-h).choose t * 2^t : ℕ) : ℝ) := by
  have he := sum_split (d := d) h t (fun _ => 1)
  rw [sum_const, nsmul_eq_mul, mul_one] at he
  rw [← he]
  have hf (a : Word d) (ha : a ∈ shell d h) :
      ∑ _b ∈ fresh a t, (1 : ℝ) = (((d-h).choose t * 2^t : ℕ) : ℝ) := by
    rw [sum_const, nsmul_eq_mul, fresh_card (mem_shell.mp ha), mul_one]
  rw [sum_congr rfl hf, sum_const, nsmul_eq_mul]

theorem marginal (h t : ℕ) (f : Word d → ℝ) :
    (∑ a ∈ shell d h, ∑ b ∈ fresh a t, f b) * #(shell d t) =
      #(shell d h) * (((d-h).choose t * 2^t : ℕ) : ℝ) * ∑ b ∈ shell d t, f b := by
  have he := sum_swap (d := d) h t (fun _ => 1)
  rw [sum_const, nsmul_eq_mul, mul_one, sum_split (d := d) h t (fun _ => 1),
    sum_const, nsmul_eq_mul, mul_one, split_count] at he
  rw [sum_swap, he]
  ring

end AkitaOriginal.Stock.Incidence
