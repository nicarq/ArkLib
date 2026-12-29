import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Range

open Finset

namespace AkitaOriginal.Stock

def modulus : ℕ := 4294967197

abbrev Word := Fin modulus
abbrev Vector := ℕ → ℤ
abbrev Tape := Fin 5242880 → Word
abbrev Extension := ℕ → ℤ
abbrev Point := ℕ → Extension
abbrev Coefficients := Fin 1073741824 → Word
abbrev Mask := ℕ → Vector

structure Level where
  blocks : ℕ
  columns : ℕ
  degree : ℕ
  carrier : ℕ
  imageRows : ℕ
  slotsLog : ℕ
  radix : ℕ
  planes : ℕ
  responsePlanes : ℕ
  slices : ℕ
  outerRows : ℕ
  outerCols : ℕ
  openRows : ℕ
  openCols : ℕ
  deriving DecidableEq

def root : Level := ⟨1024, 2560, 2048, 64, 1, 9, 8, 11, 6, 8, 1, 11264, 1, 11264⟩
def one : Level := ⟨110, 256, 2048, 128, 1, 8, 16, 8, 3, 4, 1, 1792, 1, 1760⟩
def two : Level := ⟨30, 1024, 128, 128, 10, 10, 16, 8, 3, 1, 2, 2400, 2, 240⟩
def three : Level := ⟨12, 512, 128, 128, 8, 9, 32, 7, 2, 1, 2, 672, 2, 84⟩
def four : Level := ⟨8, 256, 128, 128, 7, 8, 64, 6, 2, 1, 3, 336, 2, 48⟩
def five : Level := ⟨7, 128, 128, 128, 8, 7, 64, 6, 2, 1, 3, 336, 2, 42⟩
def terminal : Level := ⟨5, 128, 128, 128, 8, 7, 64, 6, 2, 1, 0, 0, 0, 0⟩

def field (x : ℤ) : ℤ := x % (modulus : ℤ)

def segment (x : Vector) (start : ℕ) : Vector := fun i => x (start + i)

def concat : List (ℕ × Vector) → Vector
  | [] => fun _ => 0
  | (n, x) :: xs => fun i => if i < n then x i else concat xs (i - n)

def words {n : ℕ} (t : Fin n → Word) : Vector :=
  fun i => if h : i < n then ((t ⟨i, h⟩).val : ℤ) else 0

def representative (b n : ℕ) (x : ℤ) : ℤ :=
  let hi := min ((modulus / 2 : ℕ) : ℤ) (∑ j ∈ range n, ((b / 2 : ℕ) - 1 : ℤ) * (b : ℤ) ^ j)
  if field x ≤ hi then field x else field x - modulus

def digit (b j : ℕ) (x : ℤ) : ℤ :=
  let half := ((b / 2 : ℕ) : ℤ)
  let quotient := fun z : ℤ => (z + half) / (b : ℤ)
  ((quotient^[j]) x + half) % (b : ℤ) - half

def decompose (b n width : ℕ) (x : Vector) : Vector := fun i =>
  let v := x (i / (width * n) * width + i % width)
  digit b (i / width % n) (representative b n v)

def native (f : Coefficients) : Vector := decompose 128 5 2048 (words f)

def negBits (n : ℕ) (x : Vector) : Vector := fun i =>
  -((field (-x (i % n)) / 2 ^ (i / n)) % 2)

def pack (x : Vector) : Vector := fun i =>
  let offset := i / 128 * 128 + 4 * (i % 16)
  let j := i / 16 % 4
  if j = 0 then x (offset + i % 128 / 64 * 64)
  else if i % 128 < 64 then x (offset + j) + x (offset + 64 + (4 - j))
  else x (offset + 64 + j) - x (offset + (4 - j))

def formal (d : ℕ) (x y : Vector) (k : ℕ) : ℤ :=
  ∑ i ∈ range d, if i ≤ k ∧ k < i + d then x i * y (k - i) else 0

def reduced (d : ℕ) (p : Vector) : Vector := fun k => p k - p (k + d)

def productRows (u : Tape) (d cols row : ℕ) (x : Vector) : Vector := fun k =>
  ∑ j ∈ range cols, formal d (segment (words u) ((row * cols + j) * d))
    (segment x (j * d)) k

def matrix (u : Tape) (d cols : ℕ) (x : Vector) : Vector := fun i =>
  reduced d (productRows u d cols (i / d) x) (i % d)

def block (s : Level) (x : Vector) (b : ℕ) := segment x (b * s.columns * s.degree)

def images (u : Tape) (s : Level) (x : Vector) : Vector := fun i =>
  let n := s.imageRows * s.degree
  matrix u s.degree s.columns (block s x (i / n)) (i % n)

def expanded (s : Level) (m : Mask) (b : ℕ) : Vector := fun i =>
  let stride := s.degree / s.carrier
  if i % stride = 0 then m b (i / stride) else 0

def response (s : Level) (x : Vector) (m : Mask) : Vector := fun i =>
  let d := s.degree
  ∑ b ∈ range s.blocks,
    reduced d (formal d (expanded s m b) (segment (block s x b) (i / d * d))) (i % d)

def scalar (z : ℤ) : Extension := fun k => if k = 0 then z else 0

def basis (i j k : ℕ) : ℤ :=
  if i = 0 ∨ j = 0 then (if k = i + j then 1 else 0)
  else (if k = i - j + (j - i) then if i = j then 2 else 1 else 0) +
    (if i + j < 4 ∧ k = i + j then 1 else
     if 4 < i + j ∧ k = 8 - (i + j) then -1 else 0)

def mul (a b : Extension) : Extension := fun k =>
  field (∑ i ∈ range 4, ∑ j ∈ range 4, a i * b j * basis i j k)

def eqWeight (p : Point) (offset j : ℕ) : ℕ → Extension
  | 0 => scalar 1
  | n + 1 =>
    let t := p (offset + n)
    mul (eqWeight p offset j n) (if j.testBit n then t else scalar 1 - t)

def openingEarly (s : Level) (p : Point) (x : Vector) : Vector := fun i =>
  let n := s.carrier
  let parts := s.degree / n
  let lo := if n = 64 then 5 else 4
  let b := i / (4 * n)
  let t := i / n % 4
  ∑ j ∈ range s.columns, ∑ h ∈ range parts,
    let pos := if n = 64 then j / 5 else j
    let w := mul (eqWeight p 11 pos s.slotsLog) (eqWeight p 0 h lo)
    let factor : ℤ := if n = 64 then 128 ^ (j % 5) else 1
    w t * factor * block s x b (j * s.degree + (i % n) * parts + h)

def embedded (v : Extension) : Vector := fun i =>
  if i = 0 then v 0
  else if i % 16 ≠ 0 ∨ i = 64 then 0
  else if i < 64 then v (i / 16) else -v (8 - i / 16)

def openingTrace (s : Level) (p : Point) (x : Vector) : Vector := fun i =>
  ∑ j ∈ range s.columns,
    let w := embedded (eqWeight p 5 j s.slotsLog)
    reduced 128 (formal 128 w (segment (block s x (i / 128)) (128 * j))) (i % 128)

end AkitaOriginal.Stock
