module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderWirePrefixed

@[expose] public section
/-! The direct switch binder receives a key, six contexts and four unstacked values. -/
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

def singleFields (y : Secondary .fused 1) : List Datum :=
  [switchCell y.1,.bits 6,headerArray stampCell y.2.1,headerArray linkCell (y.2.2.1 0),
    headerArray linkCell (y.2.2.2.1 0),linkCell (y.2.2.2.2.1 0),
    headerArray rootWord (y.2.2.2.2.2.1 0)]

def wireSingle : List Datum → Option Bytes
  | [sw,.bits 6,contexts,acc,mask₀,body,coeff] => do
    let s ← wireSwitch sw
    let ids ← wireVec wireStamp contexts
    let a ← wireVec wireRaw acc
    let m ← wireVec wireRaw mask₀
    let b ← wireRaw body
    let c ← wireVec wireRoot coeff
    return s ++ (ordinal 6 ++ (ids ++ (a ++ (m ++ (b ++ c)))))
  | _ => none

theorem wire_single (y : Secondary .fused 1) (small : 1 ≤ 1024) :
    wireSingle (singleFields y) = some ((HayateParentBytes.key .fused 1 small).encode y) := by
  rw [singleFields,wireSingle,wire_switch y.1,Option.bind_eq_bind,Option.bind_some,
    wire_contexts (n := 6) (by decide) y.2.1,Option.bind_some,wire_acc (y.2.2.1 0),
    Option.bind_some,wire_mask (y.2.2.2.1 0),Option.bind_some,wire_raw (y.2.2.2.2.1 0),
    Option.bind_some,wire_roots (n := 14) (by decide) (y.2.2.2.2.2.1 0)]
  simp only [HayateParentBytes.key,HayatePayload.prefixed,HayateFixedBytes.prefixed,
    NativePrefixCodec.product,gates_one,carries_none,List.nil_append,gateCount,
    ite_eq_left (show direct .fused 1 from ⟨rfl,rfl⟩),List.append_nil,Option.bind_some]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
