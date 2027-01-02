module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderWireGrid

@[expose] public section
/-! List-valued header inputs retain the lengths of the actual proof and the public statements. -/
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

structure HeaderData where
  count : Nat
  key : HayateSetupBytes.Setup
  mainHelper : Digest
  keyHelper : Digest
  arrays : Arrays
  statements : List Datum
  endpoints : List Datum
  masks : List Datum
  bodies : List Datum

def HeaderData.contexts (d : HeaderData) (b : Bool) :=
  if b then headerArray stampCell (mainContexts d.key d.mainHelper d.keyHelper)
  else headerArray stampCell (keyContexts d.key.2.2 d.keyHelper)

def HeaderData.fields (d : HeaderData) : HeaderSite → List Datum
  | .direct => [.bits 16,.bits 6,keyCell d.key,d.contexts true,d.statements.headD .vacant,
      headerList rootWord (d.arrays.main.headD []),rootWord (d.arrays.initial.headD default),
      d.endpoints.headD .vacant]
  | .fused => [.bits 16,.bits d.count,.bits 6,keyCell d.key,d.contexts true,.vector d.statements,
      headerGrid d.arrays.main,headerList rootWord d.arrays.initial,headerGrid d.arrays.mainBorrow,
      .vector d.endpoints]
  | .prefixed => [.bits 17,.bits d.count,.bits 6,keyCell d.key,d.contexts true,.vector d.statements,
      headerGrid d.arrays.main,headerGrid d.arrays.mainBorrow,.vector d.endpoints]
  | .single => [switchCell d.key.2.2,.bits 6,d.contexts false,d.endpoints.headD .vacant,
      d.masks.headD .vacant,d.bodies.headD .vacant,headerList rootWord (d.arrays.key.headD [])]
  | .batched => [.bits d.count,switchCell d.key.2.2,.bits 6,d.contexts false,.vector d.endpoints,
      .vector d.masks,.vector d.bodies,headerGrid d.arrays.key,headerGrid d.arrays.keyBorrow]

def collectedHeader (q : Arrays) (pub : HayateSetupBytes.Setup) (lh rh : Digest)
    (gs : Fin k → Gate v) (acc : Fin k → Acc) : HeaderData :=
  ⟨k,pub,lh,rh,q,(List.ofFn gs).map (gateCell v),(List.ofFn acc).map (headerArray linkCell),
    (List.ofFn gs).map fun x => headerArray linkCell x.2.1,
    (List.ofFn gs).map fun x => linkCell x.2.2⟩

theorem data_direct {gs : Fin 1 → Gate .fused} {acc : Fin 1 → Acc}
    (fit : Sized q .fused 1) :
    (collectedHeader q pub lh rh gs acc).fields .direct =
      directFields (Manifest.session q pub lh rh gs acc).x := by
  rw [directFields,Manifest.session,header_first fit.main]
  have len : q.initial.length = 1 := fit.initial
  change _ = [_,_,_,_,_,_,rootWord (vector 1 q.initial 0),_]
  rw [header_first_root len]
  rfl

theorem data_single {gs : Fin 1 → Gate .fused} {acc : Fin 1 → Acc}
    (fit : Sized q .fused 1) :
    (collectedHeader q pub lh rh gs acc).fields .single =
      singleFields (Manifest.session q pub lh rh gs acc).y := by
  rw [singleFields,Manifest.session,header_first fit.key]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
