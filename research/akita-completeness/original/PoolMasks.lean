import PoolBridge
import StockRounded
import EarlyColex
import First

open Finset AkitaAnnulus
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock
attribute [local irreducible] AkitaFilter.shell

private theorem stock_inner {c : Fin 128 → ℤ} (hs : Shell31 c) (hi : Inner c) :
    rounded c := by
  apply inner_rounded
  exact (mem_core c).mpr ⟨hs, hi⟩

private theorem stock_outer {c : Fin 128 → ℤ} (hs : Shell31 c) (hr : rounded c) :
    Outer c := by
  have hc : c ∈ AkitaFilter.shell 128 31 := by
    rw [AkitaFilter.mem_shell, ← shell31_iff]
    exact hs
  have he := rounded_outer hc hr
  rw [mem_outer] at he
  exact he.2

def stockFilter : AkitaAnnulus.Filter where
  acc c := if Shell31 c then rounded c else Inner c
  inner c hi := by
    split
    · exact stock_inner (by assumption) hi
    · exact hi
  outer c hr := by
    split at hr
    · exact stock_outer (by assumption) hr
    · exact fun k => (hr k).le.trans (by norm_num)

theorem represented_row (r : ℕ) (hr : inRange31 r) (j : Fin 128) :
    laterMask r j.val = mask31 r j := by
  rw [inRange31,card_colexSets] at hr
  exact laterMask_rank r hr j

theorem stock_accepts (c : Fin (2 ^ 130)) :
    accB stockFilter c = decide (accepted c.val) := by
  apply Bool.eq_iff_iff.mpr
  simp only [accB, decide_eq_true_eq, accepted]
  have eq : c.val / 2 ^ 31 < Nat.choose 128 31 ↔ inRange31 c.val := by
    rw [inRange31, card_colexSets]
  rw [eq]
  refine and_congr_right fun hr => ?_
  have hs := maskBij.range c hr
  simp only [stockFilter, hs, ↓reduceIte]
  exact rounded_congr (represented_row _ hr)

abbrev RawPool (n : ℕ) := Fin n → Fin (2 ^ 130)
abbrev PoolRows (W : ℕ) := Fin W → Fin 128 → ℤ

def selected {n : ℕ} (a : RawPool n) :=
  ((List.ofFn a).map Fin.val).filter (fun r => decide (accepted r))

theorem selected_eq {n : ℕ} (a : RawPool n) :
    selected a = ((List.ofFn a).filter (accB stockFilter)).map Fin.val := by
  rw [selected, List.filter_map, show (fun r => decide (accepted r)) ∘
        (@Fin.val (2 ^ 130)) = accB stockFilter from funext fun c => (stock_accepts c).symm]

def stockPool {n : ℕ} (W : ℕ) (a : RawPool n) : Option Mask :=
  if W ≤ (selected a).length then some fun r => laterMask ((selected a)[r]?.getD 0)
  else none

theorem stockPool_isSome {n W : ℕ} (a : RawPool n) :
    (stockPool W a).isSome ↔ W ≤ #(univ.filter fun i => accB stockFilter (a i) = true) := by
  rw [← success_iff (accB stockFilter) n W a, firstW_isSome_iff, stockPool, selected_eq]
  simp only [List.length_map]
  split <;> simp_all

def matchesRows {W : ℕ} (m : Mask) (t : PoolRows W) : Prop :=
  ∀ r : Fin W, ∀ i : Fin 128, m r.val i.val = t r i

theorem stockPool_selected {n W : ℕ} {a : RawPool n} {t : PoolRows W}
    (ht : poolMasks stockFilter W a = some t) :
    ∃ m, stockPool W a = some m ∧ matchesRows m t := by
  rw [poolMasks_eq] at ht
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp ht
  have hb (r : Fin W) : inRange31 (v r).val := (of_decide_eq_true
    (firstW_mem (accB stockFilter) hv r)).1
  let L := (List.ofFn a).filter (accB stockFilter)
  have hl : W ≤ L.length := (firstW_isSome_iff (W := W) (L := L)).mp
    (by rw [show firstW W L = _ from hv]; rfl)
  rw [stockPool, selected_eq, List.length_map, ite_eq_left hl]
  refine ⟨_,rfl, fun r i => ?_⟩
  have hr := lt_of_lt_of_le r.isLt hl
  have he : v r = L[r.val] := by
    have h : firstW W L = some v := hv
    rw [firstW, dite_eq_left hl] at h
    exact (congrFun (Option.some.inj h) r).symm
  change laterMask ((L.map Fin.val)[r.val]?.getD 0) i.val = mask31 (v r).val i
  rw [List.getElem?_eq_getElem (by simpa using hr : r.val < (L.map Fin.val).length),
      List.getElem_map, ← he]
  exact represented_row _ (hb r) i

def asMask {W : ℕ} (t : PoolRows W) : Mask := fun r i =>
  if hr : r < W then if hi : i < 128 then t ⟨r, hr⟩ ⟨i, hi⟩ else 0 else 0

theorem response_selected {s : Level} (hd : s.degree = 128) (hc : s.carrier = 128)
    (x : Vector) {m : Mask} {t : PoolRows s.blocks} (hm : matchesRows m t) :
    response s x m = response s x (asMask t) := by
  funext k
  refine sum_congr rfl fun r hr => ?_
  have he (y : Vector) : formal s.degree (expanded s m r) y =
      formal s.degree (expanded s (asMask t) r) y := by
    funext j
    refine sum_congr rfl fun i hi => ?_
    have hr' := mem_range.mp hr
    have hi' : i < 128 := hd ▸ mem_range.mp hi
    have hh : m r i = asMask t r i := by
      simpa [asMask,hr',hi'] using hm ⟨r,hr'⟩ ⟨i,hi'⟩
    simp only [expanded, hd, hc, show 128 / 128 = 1 by decide, Nat.div_one, hh]
  rw [he]

end AkitaOriginal.Stock
