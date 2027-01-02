module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderWireRows

@[expose] public section
/-! The direct rotation tuple has one statement and no stacked carry matrix. -/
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

def directFields (x : Primary .fused 1) : List Datum :=
  [.bits 16,.bits 6,keyCell x.1,headerArray stampCell x.2.1,gateCell .fused (x.2.2.1 0),
    headerArray rootWord (x.2.2.2.1 0),rootWord (x.2.2.2.2.1 ⟨0,by decide⟩),
    headerArray linkCell (x.2.2.2.2.2.2 0)]

def wireDirect : List Datum → Option Bytes
  | [.bits 16,.bits 6,setup,contexts,statement,coeff,initial,acc] => do
    let s ← wireKey setup
    let ids ← wireVec wireStamp contexts
    let g ← wireGate .fused statement
    let c ← wireVec wireRoot coeff
    let i ← wireRoot initial
    let a ← wireVec wireRaw acc
    return (ordinal 16 ++ ordinal 6) ++ (s ++ ([0] ++ (ids ++ (g ++ (c ++ (i ++ a))))))
  | _ => none

theorem wire_direct (x : Primary .fused 1) (small : 1 ≤ 1024) :
    wireDirect (directFields x) = some ((HayateParentBytes.rotation .fused 1 small).encode x) := by
  rw [directFields,wireDirect,wire_key x.1,Option.bind_eq_bind,Option.bind_some,
    wire_contexts (n := 17) (by decide) x.2.1,Option.bind_some,wire_gate .fused (x.2.2.1 0),
    Option.bind_some,wire_roots (n := 17) (by decide) (x.2.2.2.1 0),Option.bind_some,
    wire_root (x.2.2.2.2.1 ⟨0,by decide⟩),Option.bind_some,wire_acc (x.2.2.2.2.2.2 0)]
  simp only [HayateParentBytes.rotation,HayatePayload.prefixed,HayateFixedBytes.prefixed,NativePrefixCodec.product,
    gates_one,starts_one,carries_none,List.nil_append,gateCount,
    ite_eq_left (show direct .fused 1 from ⟨rfl,rfl⟩),List.append_nil,ite_true,Option.bind_some]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
