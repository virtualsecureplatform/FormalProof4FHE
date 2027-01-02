module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderWireWriter

@[expose] public section
/-! Recover the original commitment arrays when the verifier has checked each row size. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Request)
open HayateSetupBytes (Roots Switching)
open NativePrefixCodec (Codec)
open NativeRootMessage (Digest)
open HayatePayload (ordinal)
open WhirMultiProof (Raw)
open HayateLocations (Version)
open HayateStatementWords (Cipher Gate Acc Mask Lut)
open Wire (Bytes)
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 56000
namespace MachineCode.Blocks.Fresh
variable {α : Type} {n k : Nat} {v : Version} {cell : Datum} {cells : List Datum}
    {xs : List α} {mem : Heap} {out : Bytes}
open HayateParentBytes (direct Primary Secondary gates starts carries
  initialCount carryCount gateCount)
open HayateStatementWords (mask table accumulator gate)
open NativeByteCodec renaming digest → headerDigest
open WhirProofBytes (word)
variable {small : k ≤ 1024} {read : HeaderField} {put : α → Datum} {c : Codec α}
open Caller.Manifest (Arrays grid session vector vector_exact Rectangle Sized dimension)
open Notice.Headers (Session)
open HayateSetupBytes (mainContexts keyContexts)
open HayateRustEntry (Entry)
open HayateRustSchedule (branch)
variable {ss : List (List Digest)} {q : Arrays} {pub : HayateSetupBytes.Setup}
    {lh rh : Digest} {gs : Fin k → Gate v} {acc : Fin k → Acc} {b : Bool}

def headerGrid (ss : List (List Digest)) := headerList (headerList rootWord) ss

theorem header_array_map {β : Type} (put : β → Datum) (f : α → β) (xs : Fin k → α) :
    headerArray put (fun i => f (xs i)) = headerArray (put ∘ f) xs := by
  simp only [headerArray,headerList,List.map_ofFn,Function.comp_def]

theorem header_grid (size : Rectangle k n ss) :
    headerArray (headerArray rootWord) (grid k n ss) = headerGrid ss := by
  unfold headerGrid headerArray headerList
  apply congrArg Datum.vector
  apply List.ext_getElem
  · rw [List.length_map,List.length_ofFn,List.length_map,size.1]
  intro j hj he
  rw [List.getElem_map,List.getElem_ofFn,List.getElem_map,dimension size]
  rw [vector,List.getElem?_eq_getElem (by simpa only [List.length_map] using he),Option.getD_some]

theorem header_first (size : Rectangle 1 n ss) :
    headerArray rootWord (grid 1 n ss 0) = headerList rootWord (ss.headD []) := by
  rw [headerArray,dimension size]
  cases ss <;> rfl

theorem header_first_root {ds : List Digest} (size : ds.length = 1) :
    rootWord (vector 1 ds 0) = rootWord (ds.headD default) := by
  cases ds
  · contradiction
  rfl

theorem header_starts {ds : List Digest} (size : ds.length = k) :
    headerArray rootWord (vector k ds) = headerList rootWord ds := by
  rw [headerArray,vector_exact size]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
