module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderWireSingle

@[expose] public section
/-! Both stacked switch paths include the normalized public arrays and twelve carries per gate. -/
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

def batchedFields (y : Secondary v k) : List Datum :=
  [.bits k,switchCell y.1,.bits 6,headerArray stampCell y.2.1,
    headerArray (headerArray linkCell) y.2.2.1,headerArray (headerArray linkCell) y.2.2.2.1,
    headerArray linkCell y.2.2.2.2.1,headerArray (headerArray rootWord) y.2.2.2.2.2.1,
    headerArray (headerArray rootWord) y.2.2.2.2.2.2]

def wireBatched : List Datum → Option Bytes
  | [.bits k,sw,.bits 6,contexts,acc,masks,bodies,coeff,carry] => do
    let s ← wireSwitch sw
    let ids ← wireVec wireStamp contexts
    let as₀ ← wireVec (wireVec wireRaw) acc
    let ms ← wireVec (wireVec wireRaw) masks
    let bs ← wireVec wireRaw bodies
    let cs ← wireVec (wireVec wireRoot) coeff
    let hs ← wireVec (wireVec wireRoot) carry
    return ordinal k ++ (s ++ (ordinal 6 ++ (ids ++ (as₀ ++ (ms ++ (bs ++ (cs ++ hs)))))))
  | _ => none

theorem wire_batched (y : Secondary v k) (small : k ≤ 1024) (many : ¬ direct v k) :
    wireBatched (batchedFields y) = some ((HayateParentBytes.key v k small).encode y) := by
  rw [batchedFields,wireBatched,wire_switch y.1,Option.bind_eq_bind,Option.bind_some,
    wire_contexts (n := 6) (by decide) y.2.1,Option.bind_some,
    wire_gates small many wire_acc y.2.2.1,Option.bind_some,
    wire_gates small many wire_mask y.2.2.2.1,Option.bind_some,
    wire_gates small many wire_raw y.2.2.2.2.1,Option.bind_some,
    wire_gates small many (wire_roots (n := 14) (by decide)) y.2.2.2.2.2.1,Option.bind_some,
    wire_carries small many (n := 12) (by decide) y.2.2.2.2.2.2]
  simp only [HayateParentBytes.key,gateCount,ite_eq_right many,Option.bind_some]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
