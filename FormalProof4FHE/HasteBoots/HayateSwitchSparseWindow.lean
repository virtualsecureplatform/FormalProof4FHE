module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeSparse
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePath
public import FormalProof4FHE.HasteBoots.HayateSwitchBuffer

@[expose] public section
/-! Machine representations of the sparse path vectors and the
ordering test performed by the extracted two-element window closure. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw Pair Entry Group node single group)
open TranscriptFrame (littleEndian)
open Wire

namespace Merkle
variable {n d width : ℕ}


inductive Data where
  | raw (xs : List Raw)
  | windows (xs : List ℕ)
  | hash (v : Digest)
  | hashes (xs : List Digest)
  | buffers (xs : List Input)
  | bytes (xs : Input)
  | slice (slot start stop : ℕ)
  | range (i n : ℕ)

abbrev V := Cell Data
abbrev Mem := Locals Data (List Input)
abbrev Frame := Code.Entry Data (List Input)

def num : V → ℕ
  | .word i => i
  | _ => 0

def positions (xs : List ℕ) : V :=
  .vector xs.length (fun i => .word (xs[i]?.getD 0))

def indices (n : ℕ) (get : ℕ → V) : List ℕ :=
  List.ofFn fun i : Fin n => num (get i)

theorem indices_eq (xs : List ℕ) :
    indices xs.length (fun i => .word (xs[i]?.getD 0)) = xs := by
  apply List.ext_getElem
  · simp [indices]
  intro i hi hj
  simp [indices,num]

def pairTest (x y : ℕ) :=
  Code.evaluate (Code.plain (X := Data) (fun _ _ => none)) Code.outOfOrder 3
    [.empty,.pair (positions [x,y]) .empty]

theorem pair_eq (x y : ℕ) :
    pairTest x y = some (.flag (decide (x ≥ y))) := by rfl

def disorder : List ℕ → Option V
  | x::y::ys => do
    let .flag bad ← pairTest x y | none
    if bad then pure (.flag true) else disorder (y::ys)
  | _ => some (.flag false)

theorem ordered (xs : List ℕ) (sorted : xs.Pairwise (· < ·)) :
    disorder xs = some (.flag false) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp sorted
    cases xs with
    | nil => rfl
    | cons y ys =>
      have small : x < y := hx _ List.mem_cons_self
      rw [disorder,pair_eq]
      simp [not_le.mpr small,ih ht]

end Merkle

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
