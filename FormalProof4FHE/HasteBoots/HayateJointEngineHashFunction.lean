module
public import FormalProof4FHE.HasteBoots.HayateJointEngineInitCalls

@[expose] public section
/-! Run the extracted digest constructor on the two slice counts in the library. Its hash state records the concatenated input up to output_reset. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateSwitch.Source
open Wire Wire.Replay
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8)
open HayateReadRows (Plan)
open HayateRustChannel (Reader reply)
open HayateRustBatch (channel)
open NativeFieldVector (State)
open HayateDeferredOrder (Stage Stages)
open WhirProofBytes (Vec)
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace NativeBatch.Engine

variable {r n j cap : ℕ} {w : Fin 1024} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof} {u : Input p} {W : World} {s t parent : Transcript}
    {ps : List (Sextic × Sextic)} {xs : List Reader} {as : List Sextic}

open HayateRustUllbc
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw)
open InputIndexedOracle (Byte)
namespace DirectoryHash
variable (H : Wire.Hash)

def pack (xs : Bytes) : ArrayView := ofList (Cell.word ∘ Fin.val) xs
def unpack (x : Slot) : Bytes := Source.collect (fun z => match z with
  | .word n => ⟨n % 256,Nat.mod_lt n (by decide)⟩
  | _ => 0) x

theorem bytes (xs : Bytes) : unpack (pack xs).cell = xs := by
  rw [unpack,pack,Source.collect_ofList]
  refine (List.map_congr_left ?_).trans (List.map_id _)
  intro x _
  exact Fin.ext (Nat.mod_eq_of_lt x.isLt)

def engine : Machine Item Bytes where
  globals := empty
  call id args m := match id,args with
    | 375,[] => some (.empty,{m with state := []})
    | 376,[.ptr 3,x] => some (.empty,{m with state := m.state ++ unpack x})
    | 858,[.vector n f] => some (.iter n f 0,m)
    | 859,[.ptr i] => moveNext m i
    | 379,[.ptr 3] => some (bytes64 (H m.state),{m with state := []})
    | _,_ => none

def digestCode : Code Item Bytes := ⟨Library.digest,engine H⟩
def entry (tag xs : Slot) : Site Item Bytes := ⟨0,[(1,tag),(2,xs)],[]⟩

def call (tag xs : Slot) : Option Slot :=
  ((digestCode H).normal (entry tag xs)).map Prod.fst

def two (x y : ArrayView) : Slot := (ofList Slice.cell [x,y]).cell
def three (x y z : ArrayView) : Slot := (ofList Slice.cell [x,y,z]).cell

theorem two_parts (tag x y : ArrayView) :
    call H tag.cell (two x y) = some (bytes64 (H
      (unpack tag.cell ++ unpack x.cell ++ unpack y.cell))) := by
  have eq : (digestCode H).normal (entry tag.cell (two x y)) =
      some (bytes64 (H (unpack tag.cell ++ unpack x.cell ++ unpack y.cell)),[]) :=
    Code.normal_iff.mpr ⟨16,rfl⟩
  rw [call,eq]
  rfl

theorem three_parts (tag x y z : ArrayView) :
    call H tag.cell (three x y z) = some (bytes64 (H
      (unpack tag.cell ++ unpack x.cell ++ unpack y.cell ++ unpack z.cell))) := by
  have eq : (digestCode H).normal (entry tag.cell (three x y z)) =
      some (bytes64 (H (unpack tag.cell ++ unpack x.cell ++ unpack y.cell ++ unpack z.cell)),[]) :=
    Code.normal_iff.mpr ⟨20,rfl⟩
  rw [call,eq]
  rfl

end DirectoryHash

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
