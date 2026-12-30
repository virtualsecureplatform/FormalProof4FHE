module
public import FormalProof4FHE.HasteBoots.HayateSwitchChunkFold
public import FormalProof4FHE.HasteBoots.HayateSwitchBinaryPower

@[expose] public section
/-! Representation of the externally borrowed Residual in fold.
The frame carries the explicit Cow, common scale and immutable generator
coordinates. Mutable scales and tensor factors reside in the external state. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Shrink
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Expansion (extend)

abbrev Fn := ℕ → K

structure Term where
  scale : K
  len : ℕ
  get : ℕ → Bool → K

structure Heap where
  powers : ℕ
  terms : ℕ
  scale : Fn
  tensor : ℕ → Term

inductive Data where
  | base (x : Goldilocks)
  | ext (x : K)
  | values (n : ℕ) (get : Fn)
  | fill (n : ℕ) (value : K)

abbrev V := Cell Data
abbrev Frame := Code.Entry Data Heap
abbrev Mem := Locals Data Heap
abbrev Ans := Option (V × Mem)

def ext (x : K) : V := .custom (.ext x)
def base (x : Goldilocks) : V := .custom (.base x)
def values (n : ℕ) (f : Fn) : V := .custom (.values n f)
def owner := Code.fold.locals.length
theorem fresh : owner = 120 := rfl

def pRef (i : ℕ) : V := .subptr owner [3,i]
def tRef (i : ℕ) : V := .subptr owner [2,i]
def weight (z : Fn) (i : ℕ) := ext (z i)
def factors (f : Bool → K) : V :=
  .vector 2 fun i => ext (f (decide (i = 1)))

def wrap (own : Bool) (v : V) : V := .data (if own then 1 else 0) (fun i => if i = 0 then v else .empty)
def owned := wrap true

structure Work where
  k : ℕ
  m : ℕ
  d : ℕ
  z : Fn
  own : Bool
  src : Fn
  scale : K
  x : ℕ → Goldilocks
  heap : Heap

namespace Work

variable (q : Work)

def len := 2^q.d*q.k

structure Fits (q : Work) : Prop where
  pow : q.k = 2^q.m
  small : q.len < 2^64
  bits : q.d < 64
  factors : ∀ i < q.heap.terms, (q.heap.tensor i).len = q.m+q.d

theorem pos (ok : q.Fits) : 0 < q.k := ok.pow.symm ▸ Nat.pow_pos (by decide : 0 < 2)

theorem size (ok : q.Fits) : q.k < 2^64 :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))) ok.small

def array := values q.len q.src

def root (v : V) : V := .data 0 fun
  | 0 => v
  | 1 => ext q.scale
  | 3 => .vector q.heap.powers fun i => .pair (base (q.x i)) .empty
  | _ => .empty

def original := q.root (wrap q.own q.array)
def weights := Chunk.weights q.d q.z
def result := Chunk.sum q.k (2^q.d) q.weights q.src
def output := values q.k (extend q.result)
def updated := q.root (owned q.output)
def point := values q.d q.z

def initial : Frame :=
  ⟨0,[(1,.ptr owner),(2,.word q.k),(3,q.point),(owner,q.original)],q.heap⟩

def powerLoop (h : Heap) (i : ℕ) (pc : ℕ := 23) (extra : Live Data := []) : Frame :=
  ⟨pc,[(1,.ptr owner),(2,.word q.k),(3,q.point),(owner,q.updated),
    (49,.iter q.heap.powers pRef i)] ++ extra,h⟩

def termLoop (h : Heap) (i : ℕ) (pc : ℕ := 32) (extra : Live Data := []) : Frame :=
  ⟨pc,[(1,.ptr owner),(3,q.point),(owner,q.updated),(79,.word q.m),
    (84,.iter q.heap.terms tRef i)] ++ extra,h⟩

end Work

end Shrink

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
