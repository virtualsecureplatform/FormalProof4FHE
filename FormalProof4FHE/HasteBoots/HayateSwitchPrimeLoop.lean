module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimePass

@[expose] public section
/-! Shared invariants for the scalar and AVX2 main stages.
The four control-flow graphs have separate live slots, instruction
counts, and call tables. Each visits two halves of the current chunk. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

inductive Loop where
  | scalar
  | single (breadth recur : Effect) (d h : ℕ)
  | packed
  | four (breadth recur : Effect) (d h : ℕ)

namespace Loop

variable (l : Loop)

def body : Body :=
  match l with
  | .scalar => Code.plainBreadth
  | .single .. => Code.plainDepth
  | .packed => Code.fourBreadth
  | .four .. => Code.fourDepth

def vm : VM :=
  match l with
  | .scalar | .packed => breadthVM l.body
  | .single f g _ _ | .four f g _ _ => depthVM l.body f g

def slot := l.body.locals.length
abbrev Step := Path l.vm l.body

/-- Slot and block numbers vary in the four extracted bodies. -/
def loc (a b c d : ℕ) :=
  match l with
  | .scalar => a
  | .single .. => b
  | .packed => c
  | .four .. => d

def width := l.loc 1 1 4 4

def mem (n : ℕ) (a : Row) :=
  match l with
  | .scalar | .single .. => scalarBuffer n a
  | .packed | .four .. => wideBuffer n a

def read (a : Row) (i : ℕ) :=
  match l with
  | .scalar | .single .. => Scalar.item (a i)
  | .packed | .four .. => Prime.packed (chunk a i)

def weighted (a : Row) (i : ℕ) (w : Word) :=
  l.read (fun j => NativeGoldSolinas.mul (a j) w) i

def scalarOrSplat (w : Word) :=
  match l with
  | .scalar | .single .. => Scalar.item w
  | .packed | .four .. => Prime.packed (fun _ => w)

variable (q : Pass)

def common : Live Data :=
  let data := span q.b q.n
  let tw := table q.count q.w
  match l with
  | .scalar =>
    [(1,data),(2,unit),(3,unit),(4,tw),(7,.word q.n),(12,.word q.t),(15,.word q.m),(16,.word q.start)]
  | .single _ _ d h =>
    [(1,data),(2,unit),(3,unit),(4,tw),(7,.word q.n),(21,.word q.t),(5,.word d),(6,.word h)]
  | .packed =>
    [(2,token),(3,data),(4,unit),(6,tw),(9,.word q.n),(14,.word q.t),(17,.word q.m),(18,.word q.start)]
  | .four _ _ d h =>
    [(2,token),(3,data),(4,unit),(6,tw),(9,.word q.n),(24,.word q.t),(7,.word d),(8,.word h)]

def frame (a : Row) (pc : ℕ) (more : Live Data := []) : Frame :=
  ⟨pc,more ++ (l.slot,l.mem q.cap a)::l.common q,()⟩

def beginAt := l.frame q q.x (l.loc 15 16 17 16)
  [(l.loc 27 33 31 36,.vector (q.count-q.start) fun i => Scalar.item (q.factor i))]

def endAt := l.frame q q.y (l.loc 25 26 39 26)

def groups (j : ℕ) : V := .iter q.m
  (fun i => .pair (span (q.pos i) (2*q.t)) (Scalar.item (q.factor i))) j

def outer (j : ℕ) := l.frame q (q.upto (q.pos j)) (l.loc 22 23 32 23)
  [(l.loc 38 44 42 47,groups q j)]

def block (j : ℕ) (a : Row) (pc : ℕ) (more : Live Data) :=
  l.frame q a pc (more ++ [(l.loc 38 44 42 47,groups q (j+1))])

def active (j : ℕ) := l.block q j (q.upto (q.pos j)) (l.loc 26 27 40 27)
  [(l.loc 39 45 43 48,.present (.pair (span (q.pos j) (2*q.t)) (Scalar.item (q.factor j))))]

def halves (j : ℕ) := l.block q j (q.upto (q.pos j)) (l.loc 31 32 46 32)
  [(l.loc 44 50 48 53,Scalar.item (q.factor j)),
   (l.loc 47 53 51 56,.pair (span (q.pos j) q.t) (span (q.pos j+q.t) q.t))]

def count := q.t/l.width
def ix (i : ℕ) := l.width*i

def low (j i : ℕ) := q.pos j + l.ix i
def high (j i : ℕ) := q.pos j + q.t + l.ix i

def pair (j i : ℕ) := Cell.pair (pointer l.slot l.width (l.low q j i))
    (pointer l.slot l.width (l.high q j i))

def lanes (j i : ℕ) : V := .iter (l.count q) (l.pair q j) i

def current (j i : ℕ) := q.cursor (q.pos j) (l.ix i) (l.ix i)
def pending (j i : ℕ) := q.cursor (q.pos j) (l.ix i+l.width) (l.ix i)

def inner (j i : ℕ) (a : Row) (pc : ℕ) (more : Live Data) :=
  l.block q j a pc (more ++ [(l.loc 54 60 69 74,l.lanes q j i),
    (l.loc 44 50 60 65,l.scalarOrSplat (q.factor j))])

def head (j i : ℕ) := l.inner q j i (l.current q j i) (l.loc 36 43 83 51) []

def stage (j i : ℕ) (pc : ℕ) (more : Live Data) :=
  l.inner q j (i+1) (l.current q j i) pc more

def selected (j i : ℕ) := l.stage q j i (l.loc 40 47 94 55)
  [(l.loc 55 61 70 75,.present (l.pair q j i))]

end Loop

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
