module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeHash
public import FormalProof4FHE.HasteBoots.HayateSwitchSparseReturn

@[expose] public section
/-! Execute the bounds checks and shared slice projection in all
eight lanes of the parent hash callback. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw raw)
open TranscriptFrame (littleEndian)
open Wire

namespace Hashing
variable {n d width : ℕ}


abbrev ColumnData := ℕ × List Raw
abbrev Chunk := List ℕ × List Raw

inductive Data where
  | bytes (u : Input)
  | messages (us : List Input)
  | digest (r : Digest)
  | hashes (hs : List Digest)
  | raw (ys : List Raw)
  | indices (ids : List ℕ)
  | cols (cs : List (List Raw))
  | parts (ps : List (List ℕ))
  | chunks (gs : List Chunk)
  | columns (xs : List ColumnData)
  | slots (p n : ℕ)
  | lanes (p : ℕ) (ids : List ℕ)
  | jobs (p offset : ℕ) (xs : List ColumnData)

abbrev V := Cell Data
abbrev Mem := Locals Data (List Input)
abbrev Frame := Code.Entry Data (List Input)
abbrev Answer := Reply Data (List Input)

def groupCell (xs : List Input) : V :=
  .vector xs.length (fun j => .custom (.bytes (xs[j]?.getD [])))

def toSlice (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 434,[.custom (.bytes x)] => some (.custom (.bytes x))
  | _,_ => none

def select (group : V) (i : ℕ) : Option Input := do
  let .custom (.bytes us) ← Code.evaluate (Code.plain toSlice) Code.sliceAt 3
    [.pair group .empty,.pair (.word i) .empty] | none
  return us

def array (group : V) := (List.range 8).mapM (select group)

theorem eight (xs : List Input) (size : xs.length = 8) :
    array (groupCell xs) = some xs := by
  iterate 8
    obtain _|⟨x,xs⟩ := xs
    · simp at size
  cases xs with
  | nil => rfl
  | cons => simp at size

end Hashing

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
