module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderWireData

@[expose] public section
/-! Match untruncated vector fields to the two rotation formats and their common switch format. -/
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

theorem header_carry {n : Nat} (many : ¬ direct v k) (size : Rectangle k n ss) :
    headerArray (headerArray rootWord) (grid (carryCount v k) n ss) = headerGrid ss := by
  rw [carryCount,ite_eq_right many]
  exact header_grid size

theorem data_fused {gs : Fin k → Gate .fused} (fit : Sized q .fused k)
    (many : ¬ direct .fused k) :
    (collectedHeader q pub lh rh gs acc).fields .fused =
      fusedFields (Manifest.session q pub lh rh gs acc).x := by
  rw [fusedFields,Manifest.session,header_grid fit.main,header_starts fit.initial,
    header_carry many fit.mainBorrow]
  rfl

theorem data_prefixed {gs : Fin k → Gate .prefixed} (fit : Sized q .prefixed k) :
    (collectedHeader q pub lh rh gs acc).fields .prefixed =
      prefixedFields (Manifest.session q pub lh rh gs acc).x := by
  have many : ¬ direct .prefixed k := fun h => by cases h.1
  rw [prefixedFields,Manifest.session,header_grid fit.main,header_carry many fit.mainBorrow]
  rfl

theorem data_batched (fit : Sized q v k) (many : ¬ direct v k) :
    (collectedHeader q pub lh rh gs acc).fields .batched =
      batchedFields (Manifest.session q pub lh rh gs acc).y := by
  rw [batchedFields,Manifest.session,header_grid fit.key,header_carry many fit.keyBorrow]
  simp only [collectedHeader,HeaderData.fields,HeaderData.contexts,Bool.false_eq_true,
    ite_false,headerArray,headerList,List.map_ofFn,Function.comp_def]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
