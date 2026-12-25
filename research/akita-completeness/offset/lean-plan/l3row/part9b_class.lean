import L3RowPrelude
import part1_tools
import part2_units
import part3_rowlaw
import part4_count
import part5_masks
import part6_rows
import part7_xtail
import part8_top
import part9a_tools

/-! ## One coefficient of one position: the model's event under the hazard bound -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows AkitaOffset AkitaOffset.C1 ColexLaw OffsetDigit

/-- The field cells of `S_3`, the answers of one L2 attempt and of one L3 attempt. -/
abbrev Om3 : Type :=
  ((Offs 300 384 × Offs 30 384) × ((Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256))) ×
    ((Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32))

/-- The field elements of `S_3` in the order of `mkWit`. -/
def fldOf (φ : Offs 300 384 × Offs 30 384) (f : Fin (30 + 300)) : Fin 128 → Zq :=
  if h : f.val < 30 then φ.2.1 ⟨f.val, h⟩ else φ.1.1 ⟨f.val - 30, by omega⟩

/-- The binary scalars of `S_3` in the order of `mkWit`. -/
def binOf (b : (Fin 384 → Zq) × (Fin 384 → Zq)) (v : Fin (384 + 384)) : Zq :=
  if h : v.val < 384 then b.1 ⟨v.val, h⟩ else b.2 ⟨v.val - 384, by omega⟩

theorem mkWit_fld (y : Fin 1024 → Fin 128 → ℤ) (φ : Offs 300 384 × Offs 30 384) :
    (mkWit y φ).fld = fldOf φ := rfl

theorem mkWit_bin (y : Fin 1024 → Fin 128 → ℤ) (φ : Offs 300 384 × Offs 30 384) :
    (mkWit y φ).bin = binOf (φ.1.2, φ.2.2) := rfl

theorem fldOf_add (a b : Offs 300 384 × Offs 30 384) (f : Fin (30 + 300)) :
    fldOf (a + b) f = fldOf a f + fldOf b f := by
  unfold fldOf
  split_ifs <;> rfl

theorem fldOf_zero (f : Fin (30 + 300)) : fldOf 0 f = 0 := by
  unfold fldOf
  split_ifs <;> rfl

/-- The binary scalars. -/
abbrev Bins : Type := (Fin 384 → Zq) × (Fin 384 → Zq)

/-- The answers the top rows and `nb` further rows read. -/
abbrev Tb (nb : ℕ) : Type := Tp × (Fin nb → Fin (2 ^ 129))

/-- The answers the low rows, `nF` field rows and the offset read, masks apart from sources. -/
abbrev Xu (nF : ℕ) : Type :=
  (((Fin 4 → Fin (2 ^ 129)) × (Fin 4 → Fin 128 → Fin 256)) ×
    ((Fin nF → Fin (2 ^ 129)) × (Fin nF → Fin 128 → Zq))) × Fin 32

/-- Each row's mask with its source. -/
def zipX (nF : ℕ) : Xu nF ≃ Xz nF where
  toFun x := ((fun i => (x.1.1.1 i, x.1.1.2 i), fun i => (x.1.2.1 i, x.1.2.2 i)), x.2)
  invFun y := (((fun i => (y.1.1 i).1, fun i => (y.1.1 i).2),
    (fun i => (y.1.2 i).1, fun i => (y.1.2 i).2)), y.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The projection of the answers to those that coefficient `k` of position `p` reads. -/
def proj {nF nb : ℕ} (ρ : (Fin 2 ⊕ Fin 4) ⊕ (Fin nF ⊕ Fin nb) → Fin 12) (eT : Fin 2 → Fin 1024)
    (eL : Fin 4 → Fin 1024) (fe : Fin nF → Fin (30 + 300)) (p : Fin 512) (k : Fin 128) :
    Om3 →+ Bins × (Tb nb × Xu nF) where
  toFun w := ((w.1.1.1.2, w.1.1.2.2),
    ((((w.1.2.1, fun m => w.1.2.2 (eT m)), fun m => w.2.1 (ρ (Sum.inl (Sum.inl m)))),
      fun i => w.2.1 (ρ (Sum.inr (Sum.inr i)))),
    ((((fun i => w.2.1 (ρ (Sum.inl (Sum.inr i)))), fun i => w.1.2.2 (eL i)),
      ((fun i => w.2.1 (ρ (Sum.inr (Sum.inl i)))), fun i => fldOf w.1.1 (fe i))), w.2.2 p k)))
  map_zero' := by
    have e : (fun i => fldOf (0 : Offs 300 384 × Offs 30 384) (fe i)) = 0 :=
      funext fun i => fldOf_zero (fe i)
    show (_, (_, ((_, (_, fun i => fldOf (0 : Offs 300 384 × Offs 30 384) (fe i))), _))) = _
    rw [e]
    rfl
  map_add' a b := by
    have e : (fun i => fldOf (a.1.1 + b.1.1) (fe i)) =
        (fun i => fldOf a.1.1 (fe i)) + fun i => fldOf b.1.1 (fe i) :=
      funext fun i => fldOf_add _ _ (fe i)
    show (_, (_, ((_, (_, fun i => fldOf (a.1.1 + b.1.1) (fe i))), _))) = _
    rw [e]
    rfl

theorem proj_surj {nF nb : ℕ} (ρ : (Fin 2 ⊕ Fin 4) ⊕ (Fin nF ⊕ Fin nb) ≃ Fin 12)
    (eT : Fin 2 → Fin 1024) (eL : Fin 4 → Fin 1024)
    (heI : Function.Injective (Sum.elim eT eL)) (fe : Fin nF → Fin (30 + 300))
    (hfe : Function.Injective fe) (p : Fin 512) (k : Fin 128) :
    Function.Surjective (proj ρ eT eL fe p k) := by
  rintro ⟨β, ⟨⟨⟨⟨c2, ut⟩, c3t⟩, cb⟩, ⟨⟨⟨cl, ul⟩, ⟨cf, vf⟩⟩, U⟩⟩⟩
  let G : Fin (30 + 300) → Fin 128 → Zq := Function.extend fe vf 0
  let φ : Offs 300 384 × Offs 30 384 :=
    ((fun i => G ⟨i.val + 30, by omega⟩, β.1), (fun i => G ⟨i.val, by omega⟩, β.2))
  have hφ : ∀ f, fldOf φ f = G f := by
    intro f
    unfold fldOf
    split_ifs with h
    · rfl
    · exact congrArg G (Fin.ext (by simp only []; omega))
  let u2 : Fin 1024 → Fin 128 → Fin 256 := Function.extend (Sum.elim eT eL) (Sum.elim ut ul) 0
  have huT : ∀ m, u2 (eT m) = ut m := fun m =>
    heI.extend_apply (Sum.elim ut ul) 0 (Sum.inl m)
  have huL : ∀ i, u2 (eL i) = ul i := fun i =>
    heI.extend_apply (Sum.elim ut ul) 0 (Sum.inr i)
  let c3 : Fin 12 → Fin (2 ^ 129) := fun r =>
    Sum.elim (Sum.elim c3t cl) (Sum.elim cf cb) (ρ.symm r)
  have hc3 : ∀ x, c3 (ρ x) = Sum.elim (Sum.elim c3t cl) (Sum.elim cf cb) x := fun x => by
    simp only [c3, Equiv.symm_apply_apply]
  refine ⟨((φ, (c2, u2)), (c3, fun _ _ => U)), ?_⟩
  refine Prod.ext rfl (Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl ?_) ?_) ?_)
    (Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) rfl))
  · exact funext fun m => huT m
  · exact funext fun m => hc3 _
  · exact funext fun i => hc3 _
  · exact funext fun i => hc3 _
  · exact funext fun i => huL i
  · exact funext fun i => hc3 _
  · exact funext fun i => (hφ (fe i)).trans (hfe.extend_apply vf 0 i)

/-- Every L3 mask has its support in the cylinders `0..7`. -/
def Early (c : Fin 12 → Fin (2 ^ 129)) : Prop := ∀ r, earlyM (mask31 (c r).val)

/-- The packed cells of `S_2` under the two top elements. -/
def cS (s : S2) (eT : Fin 2 → Fin 1024) (m : Fin 2) (r : Fin 30) : Fin 128 → ℤ :=
  pack (cells2 s (r.val * 1024 + (eT m).val))

/-- The two top cells pass the L2 range test. -/
def LgT (s : S2) (eT : Fin 2 → Fin 1024) (τ : Tp) : Prop :=
  Legal (tcM (cS s eT) (fun r => mask31 (τ.1.1 r).val) τ.1.2)

/-- The value of the two top rows. -/
def YtT (k : Fin 128) (s : S2) (eT : Fin 2 → Fin 1024) (τ : Tp) : ℤ :=
  ytM k (cS s eT) (fun r => mask31 (τ.1.1 r).val) τ.1.2 (mask31 (τ.2 0).val) (mask31 (τ.2 1).val)

/-- The value of the further rows. -/
def YbT (k : Fin 128) {nb : ℕ} (bcell : Fin nb → Bins → Fin 128 → ℤ) (β : Bins)
    (cb : Fin nb → Fin (2 ^ 129)) : ℤ :=
  ∑ i, rv k (mask31 (cb i).val) (bcell i β)

/-- The value of the low rows, the field rows and the offset. -/
def XvT (k : Fin 128) (s : S2) (eL : Fin 4 → Fin 1024) (δ : Fin 4 → Fin 2) (d : Fin 8) {nF : ℕ}
    (τ : Tp) (x : Xu nF) : ℤ :=
  (mX k δ (fun i => z2 s τ.1.1 (eL i)) d (zipX nF x) : ℤ) - (496 * (4 + nF) + 16)

theorem tcM_eq (s : S2) (eT : Fin 2 → Fin 1024)
    (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (m : Fin 2) (j : Fin 128) :
    tcM (cS s eT) (fun r => mask31 (a2.1 r).val) (fun m => a2.2 (eT m)) m j =
      digit 16 3 (y2 s a2 (eT m) j) 2 := by
  rw [y2_eq, digit_top]
  rfl

theorem ex_cast {v : ℤ} (h : |v| ≤ 496) : ((ex v : ℕ) : ℤ) = v + 496 := by
  unfold ex
  rw [abs_le] at h
  omega

theorem lowCell_mem (δ : Fin 2) (z : Fin 128 → ℤ) (u : Fin 128 → Fin 256) (j : Fin 128) :
    -8 ≤ lowCell δ z u j ∧ lowCell δ z u j ≤ 7 := cellU_mem _ j

theorem fCell_mem (d : Fin 8) (v : Fin 128 → Zq) (j : Fin 128) :
    -8 ≤ fCell d v j ∧ fCell d v j ≤ 7 := FieldDigits.digit16_mem (v j) d

theorem ex_rv (k : Fin 128) (c : Fin (2 ^ 129)) (l : Fin 128 → ℤ)
    (he : earlyM (mask31 c.val)) (hl : ∀ j, -8 ≤ l j ∧ l j ≤ 7) :
    ((ex (rv k (mask31 c.val) l) : ℕ) : ℤ) = rv k (mask31 c.val) l + 496 :=
  ex_cast (rv_abs_le k _ l (mask31_abs _) (earlyS_card he) hl)

/-- The tested value of L3 at coefficient `k` of position `p`, split by rows. -/
theorem link_value (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Fin 512)
    (k : Fin 128) {nF nb : ℕ} (ρ : (Fin 2 ⊕ Fin 4) ⊕ (Fin nF ⊕ Fin nb) ≃ Fin 12)
    (eT : Fin 2 → Fin 1024) (eL : Fin 4 → Fin 1024) (δ : Fin 4 → Fin 2)
    (fe : Fin nF → Fin (30 + 300)) (d : Fin 8) (bcell : Fin nb → Bins → Fin 128 → ℤ)
    (φ : Offs 300 384 × Offs 30 384)
    (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256))
    (a3 : (Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32))
    (hT : ∀ m : Fin 2, rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inl m))) =
      fun j => digit 16 3 (y2 s a2 (eT m) j) 2)
    (hL : ∀ i : Fin 4, rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inr i))) =
      fun j => digit 16 3 (y2 s a2 (eL i) j) (δ i).val)
    (hF : ∀ i : Fin nF, rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inr (Sum.inl i))) =
      fCell d (fldOf φ (fe i)))
    (hB : ∀ i : Fin nb, rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inr (Sum.inr i))) =
      bcell i (φ.1.2, φ.2.2))
    (hE : Early a3.1) :
    y3 bl (mkWit (y2 s a2) φ) a3 p k =
      (YtT k s eT ((a2.1, fun m => a2.2 (eT m)), fun m => a3.1 (ρ (Sum.inl (Sum.inl m)))) +
        YbT k bcell (φ.1.2, φ.2.2) (fun i => a3.1 (ρ (Sum.inr (Sum.inr i))))) +
      XvT k s eL δ d ((a2.1, fun m => a2.2 (eT m)), fun m => a3.1 (ρ (Sum.inl (Sum.inl m))))
        ((((fun i => a3.1 (ρ (Sum.inl (Sum.inr i)))), fun i => a2.2 (eL i)),
          ((fun i => a3.1 (ρ (Sum.inr (Sum.inl i)))), fun i => fldOf φ (fe i))), a3.2 p k) := by
  have hLc : ∀ i : Fin 4, rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inr i))) =
      lowCell (δ i) (z2 s a2.1 (eL i)) (a2.2 (eL i)) := fun i => by
    rw [hL i]
    funext j
    rw [y2_eq, digit_lowCell]
  have hTc : ∀ m : Fin 2, rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inl m))) =
      tcM (cS s eT) (fun r => mask31 (a2.1 r).val) (fun m => a2.2 (eT m)) m := fun m => by
    rw [hT m]
    funext j
    rw [tcM_eq]
  have e1 : ∀ i : Fin 4,
      ((ex (rv k (mask31 (a3.1 (ρ (Sum.inl (Sum.inr i)))).val)
        (lowCell (δ i) (z2 s a2.1 (eL i)) (a2.2 (eL i)))) : ℕ) : ℤ) =
      rv k (mask31 (a3.1 (ρ (Sum.inl (Sum.inr i)))).val)
        (rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inr i)))) + 496 := fun i => by
    rw [hLc i]
    exact ex_rv k _ _ (hE _) (lowCell_mem _ _ _)
  have e2 : ∀ i : Fin nF,
      ((ex (rv k (mask31 (a3.1 (ρ (Sum.inr (Sum.inl i)))).val)
        (fCell d (fldOf φ (fe i)))) : ℕ) : ℤ) =
      rv k (mask31 (a3.1 (ρ (Sum.inr (Sum.inl i)))).val)
        (rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inr (Sum.inl i)))) + 496 := fun i => by
    rw [hF i]
    exact ex_rv k _ _ (hE _) (fCell_mem _ _)
  have e3 : YtT k s eT ((a2.1, fun m => a2.2 (eT m)), fun m => a3.1 (ρ (Sum.inl (Sum.inl m)))) =
      ∑ m : Fin 2, rv k (mask31 (a3.1 (ρ (Sum.inl (Sum.inl m)))).val)
        (rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inl m)))) := by
    rw [Fin.sum_univ_two, hTc 0, hTc 1]
    rfl
  have e4 : YbT k bcell (φ.1.2, φ.2.2) (fun i => a3.1 (ρ (Sum.inr (Sum.inr i)))) =
      ∑ i : Fin nb, rv k (mask31 (a3.1 (ρ (Sum.inr (Sum.inr i)))).val)
        (rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inr (Sum.inr i)))) := by
    unfold YbT
    exact sum_congr rfl fun i _ => by rw [hB i]
  have e5 : XvT k s eL δ d ((a2.1, fun m => a2.2 (eT m)), fun m => a3.1 (ρ (Sum.inl (Sum.inl m))))
        ((((fun i => a3.1 (ρ (Sum.inl (Sum.inr i)))), fun i => a2.2 (eL i)),
          ((fun i => a3.1 (ρ (Sum.inr (Sum.inl i)))), fun i => fldOf φ (fe i))), a3.2 p k) =
      (∑ i : Fin 4, rv k (mask31 (a3.1 (ρ (Sum.inl (Sum.inr i)))).val)
        (rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inr i)))) +
      ∑ i : Fin nF, rv k (mask31 (a3.1 (ρ (Sum.inr (Sum.inl i)))).val)
        (rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inr (Sum.inl i))))) +
      (((a3.2 p k).val : ℤ) - 16) := by
    unfold XvT mX zipX
    simp only [Equiv.coe_fn_mk]
    push_cast
    rw [sum_congr rfl fun i _ => e1 i, sum_congr rfl fun i _ => e2 i, sum_add_distrib,
      sum_add_distrib, sum_const, sum_const, card_univ, card_univ, Fintype.card_fin,
      Fintype.card_fin]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [y3_rows, ← ρ.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    e3, e4, e5]
  ring

end L3Row
