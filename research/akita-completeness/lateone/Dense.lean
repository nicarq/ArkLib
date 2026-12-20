import Lean

namespace AkitaDense

def residue (i : Nat) : Nat := (256*i) % 11

def cut (x : Nat) : Bool := ((List.range 9).map residue).contains (x%11)

def longStart (x : Nat) : Bool := decide ((x+2)%11 < 6)

def available (phase : Nat) : Nat :=
  ((List.range 54).filter fun x => longStart (x+11-phase)).length

theorem spacing :
    (List.range 9).map residue = [0, 3, 6, 9, 1, 4, 7, 10, 2] ∧
    ((List.range 11).filter cut) = [0, 1, 2, 3, 4, 6, 7, 9, 10] ∧
    ((List.range 11).filter longStart) = [0, 1, 2, 3, 9, 10] := by decide

theorem fixedLast : available (63%11) = 29 := by decide

theorem complete (phase : Nat) (h : phase < 11) : available phase ≤ 30 := by
  have : phase = 0 ∨ phase = 1 ∨ phase = 2 ∨ phase = 3 ∨ phase = 4 ∨ phase = 5 ∨
      phase = 6 ∨ phase = 7 ∨ phase = 8 ∨ phase = 9 ∨ phase = 10 := by omega
  rcases this with e|e|e|e|e|e|e|e|e|e|e <;> rw [e] <;> decide

structure Proposal where
  p : Nat
  q : Nat
  exterior : Nat
  b : Nat
  r : Nat
  limited : Nat
  gains : Nat
  spare : Nat
  positive : 1 ≤ r
  rank : r ≤ 2
  pair : limited ≤ 1
  earlier : r + limited ≤ b
  basis : exterior + gains = p
  width : 8*b + q ≤ p + b + 4*limited
  outside : exterior + 1 ≤ q + r
  pivots : gains + spare + q ≤ p + b

theorem needed (p : Proposal) :
    7*p.b + 1 ≤ p.gains + 4*p.limited + p.r ∧ p.spare + 1 ≤ p.b + p.r := by
  have := p.basis
  have := p.width
  have := p.outside
  have := p.pivots
  omega

structure Component (b : Nat) where
  gains : Nat
  spare : Nat
  paid : 1 ≤ spare
  lastTen : min 10 (gains + spare) ≤ b + spare

theorem shortComponent {b : Nat} (hb : b ≤ 4) (c : Component b) (hs : c.spare ≤ 5) :
    c.gains ≤ b * c.spare := by
  have := c.lastTen
  have h := Nat.mul_le_mul_left b c.paid
  rw [Nat.mul_one] at h
  omega

theorem shortSum {b : Nat} (hb : b ≤ 4) (cs : List (Component b))
    (hs : (cs.map Component.spare).sum ≤ 5) :
    (cs.map Component.gains).sum ≤ b * (cs.map Component.spare).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons] at hs ⊢
    rw [Nat.mul_add]
    exact Nat.add_le_add (shortComponent hb c (by omega)) (ih (by omega))

structure Short (p : Proposal) where
  components : List (Component p.b)
  last : Nat
  tail : 1 < last → 9 ≤ p.spare
  count : (components.map Component.gains).sum + last = p.gains
  budget : (components.map Component.spare).sum ≤ p.spare

theorem smallBound (p : Proposal) (hb : p.b ≤ 4) (w : Short p) :
    p.gains ≤ p.b * p.spare + 1 := by
  have := p.rank
  have := (needed p).2
  have := w.tail
  have := w.count
  have := w.budget
  have h := Nat.le_trans (shortSum hb w.components (by omega)) (Nat.mul_le_mul_left p.b w.budget)
  omega

theorem smallImpossible (p : Proposal) (hb : p.b ≤ 4) (w : Short p) : False := by
  have := p.positive
  have := p.rank
  have := p.pair
  have := p.earlier
  obtain ⟨h, k⟩ := needed p
  have l := smallBound p hb w
  have : p.b = 1 ∨ p.b = 2 ∨ p.b = 3 ∨ p.b = 4 := by omega
  rcases this with e|e|e|e <;> rw [e] at l <;> omega

structure Run where
  long : Nat
  short : Nat
  wide : Nat
  separate : long + short ≤ wide + 1
  between : long ≤ short + 1

theorem runCounts (runs : List Run) :
    (runs.map Run.long).sum + (runs.map Run.short).sum ≤
      (runs.map Run.wide).sum + runs.length ∧
    (runs.map Run.long).sum ≤ (runs.map Run.short).sum + runs.length := by
  induction runs with
  | nil => simp
  | cons a runs ih =>
    have := a.separate
    have := a.between
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

structure Long (p : Proposal) where
  runs : List Run
  occupied : Nat
  units : Nat
  final : Nat
  last : final ≤ 1
  blocks : occupied ≤ (runs.map Run.long).sum
  gains : p.gains = units + (runs.map Run.short).sum + (runs.map Run.wide).sum + final
  budget : (runs.map Run.wide).sum + runs.length ≤ p.spare
  six : units ≤ 6*occupied
  phase : Nat
  valid : phase < 11
  total : units ≤ available phase + 1
  clipped : final = 1 → phase = 63%11 ∧ units ≤ available phase
  endpoints : p.limited = 1 → units + final ≤ 4*occupied + 5

theorem wideBound (p : Proposal) (w : Long p) :
    w.occupied ≤ p.spare ∧
    p.gains + 3*w.occupied ≤ w.units + w.final + 3*p.spare := by
  have := w.blocks
  have := w.gains
  have := w.budget
  have := runCounts w.runs
  omega

theorem longBound (p : Proposal) (w : Long p) :
    p.gains ≤ 15 + 3*p.spare ∧ (p.limited = 1 → p.gains ≤ 4*p.spare + 5) := by
  have := wideBound p w
  have := w.six
  have := w.last
  have htotal : w.units ≤ 31 := Nat.le_trans w.total (Nat.succ_le_succ (complete _ w.valid))
  have hclip : w.final = 1 → w.units ≤ 29 := by
    intro he
    obtain ⟨hphase, hu⟩ := w.clipped he
    rw [hphase, fixedLast] at hu
    exact hu
  have := w.endpoints
  by_cases h : w.occupied ≤ 5
  · by_cases h' : w.final = 1 <;> omega
  · omega

theorem longImpossible (p : Proposal) (hb : 5 ≤ p.b) (w : Long p) : False := by
  have := p.rank
  have := p.pair
  have := needed p
  have := longBound p w
  omega

theorem excluded (p : Proposal) (short : p.b ≤ 4 → Nonempty (Short p))
    (long : 5 ≤ p.b → Nonempty (Long p)) : False := by
  by_cases hb : p.b ≤ 4
  · obtain ⟨w⟩ := short hb
    exact smallImpossible p hb w
  · obtain ⟨w⟩ := long (by omega)
    exact longImpossible p (by omega) w

end AkitaDense
