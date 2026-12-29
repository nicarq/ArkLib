import StockSource

open Finset

namespace AkitaOriginal.Stock

abbrev Pieces := List (ℕ × Vector)

def Level.outerDegree (s : Level) : ℕ := if s.degree = 2048 then 256 else 128

def Level.openWidth (s : Level) : ℕ := if s.degree = 2048 then 4 * s.carrier else 128

def Level.tWidth (s : Level) := s.imageRows * s.degree * s.planes

def Level.zWidth (s : Level) := s.columns * s.degree * s.responsePlanes

def Level.bLength (s : Level) := s.slices * s.outerRows * s.outerDegree

def Level.dLength (s : Level) := s.openRows * s.outerDegree

def outerProduct (u : Tape) (s : Level) (td : Vector) (row : ℕ) : Vector :=
  let a := row / s.outerRows
  let start := a * s.blocks / s.slices
  let stop := (a + 1) * s.blocks / s.slices
  let x := concat [((stop - start) * s.tWidth, segment td (start * s.tWidth))]
  productRows u s.outerDegree s.outerCols (row % s.outerRows) x

def upper (d : ℕ) (p : ℕ → Vector) : Vector := fun i => p (i / d) (d + i % d)

def outputs (d : ℕ) (p : ℕ → Vector) : Vector := fun i =>
  reduced d (p (i / d)) (i % d)

def consistency (s : Level) (e : Vector) (m : Mask) : Vector := fun i =>
  let n := s.carrier
  ∑ b ∈ range s.blocks,
    formal n (m b) (segment e (b * 4 * n + i / n * n)) (n + i % n)

def aQuotient (u : Tape) (s : Level) (t z : Vector) (m : Mask) : Vector := fun i =>
  let d := s.degree
  (∑ b ∈ range s.blocks, formal d (expanded s m b) (segment t (b * d)) (i + d)) -
    productRows u d s.columns 0 z (i + d)

def quotient (s : Level) (n d : ℕ) (x : Vector) : ℕ × Vector :=
  (n * s.planes, decompose s.radix s.planes d x)

def compression (u : Tape) (s : Level) (d nY nH : ℕ) (y h : Vector) :
    Pieces × Vector × Vector :=
  let f := negBits nY y
  let g := negBits nH h
  let v := productRows u d (nY * 32 / d) 0 f
  let w := productRows u d (nH * 32 / d) 0 g
  let main := [(nY * 32, f), (nH * 32, g)]
  let tail := if s.degree = 2048 then
    [quotient s d d (segment v d), quotient s d d (segment w d)] else []
  (main ++ tail, reduced d v, reduced d w)

def compressed (u : Tape) (s : Level) (y h : Vector) : Pieces :=
  let a := compression u s 128 s.bLength s.dLength y h
  let b := compression u s 64 128 128 a.2.1 a.2.2
  a.1 ++ b.1

def suffix (u : Tape) (s : Level) (m : Mask) (t e z td ed : Vector) : Pieces :=
  let db := s.outerDegree
  let b := outerProduct u s td
  let d := fun j => productRows u db s.openCols j ed
  let tail := if s.degree = 2048 then
    [quotient s s.openWidth s.openWidth (consistency s e m),
     quotient s s.degree s.degree (aQuotient u s t z m),
     quotient s s.bLength db (upper db b),
     quotient s s.dLength db (upper db d)] else []
  if s = four ∨ s = five then [] else
    tail ++ compressed u s (outputs db b) (outputs db d)

def foldParts (u : Tape) (s : Level) (p : Point) (x : Vector) (m : Mask) : Pieces :=
  let z := response s x m
  let t := images u s x
  let e := if s.degree = 2048 then openingEarly s p x else openingTrace s p x
  let zd := decompose s.radix s.responsePlanes s.degree z
  let ed := decompose s.radix s.planes s.outerDegree e
  let td := decompose s.radix s.planes s.outerDegree t
  [(s.zWidth, zd), (s.blocks * s.openWidth * s.planes, ed), (s.blocks * s.tWidth, td)] ++
    suffix u s m t e z td ed

def next (u : Tape) (s : Level) (p : Point) (x : Vector) (m : Mask) : Vector :=
  let y := concat (foldParts u s p x m)
  if s = root then y else pack y

def widths (s : Level) : List ℕ :=
  let u : Tape := fun _ => ⟨0, by decide⟩
  (foldParts u s (fun _ => scalar 0) (fun _ => 0) (fun _ _ => 0)).map Prod.fst

theorem raw_lengths :
    [root, one, two, three, four, five].map (fun s => (widths s).sum) =
      [57546368, 3908608, 755712, 252416, 114688, 81152] := by decide

theorem l3_layout :
    widths two = [393216, 30720, 307200, 8192, 8192, 4096, 4096] := by decide

theorem l4_layout :
    widths three = [131072, 10752, 86016, 8192, 8192, 4096, 4096] := by decide

end AkitaOriginal.Stock
