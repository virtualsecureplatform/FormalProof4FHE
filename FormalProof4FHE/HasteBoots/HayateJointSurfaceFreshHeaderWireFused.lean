module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderWireDirect

@[expose] public section
/-! Serialize per-gate inputs, initial roots, carries and endpoints for batched v16. -/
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

def fusedFields (x : Primary .fused k) : List Datum :=
  [.bits 16,.bits k,.bits 6,keyCell x.1,headerArray stampCell x.2.1,
    headerArray (gateCell .fused) x.2.2.1,headerArray (headerArray rootWord) x.2.2.2.1,
    headerArray rootWord x.2.2.2.2.1,headerArray (headerArray rootWord) x.2.2.2.2.2.1,
    headerArray (headerArray linkCell) x.2.2.2.2.2.2]

def wireFused : List Datum → Option Bytes
  | [.bits 16,.bits k,.bits 6,setup,contexts,statements,coeff,initial,carry,acc] => do
    let s ← wireKey setup
    let ids ← wireVec wireStamp contexts
    let gs ← wireVec (wireGate .fused) statements
    let cs ← wireVec (wireVec wireRoot) coeff
    let is₀ ← wireVec wireRoot initial
    let hs ← wireVec (wireVec wireRoot) carry
    let as₀ ← wireVec (wireVec wireRaw) acc
    return (ordinal 16 ++ ordinal k ++ ordinal 6) ++
      (s ++ ([0] ++ (ids ++ (gs ++ (cs ++ (is₀ ++ (hs ++ as₀)))))))
  | _ => none

theorem wire_fused (x : Primary .fused k) (small : k ≤ 1024) (many : ¬ direct .fused k) :
    wireFused (fusedFields x) = some ((HayateParentBytes.rotation .fused k small).encode x) := by
  rw [fusedFields,wireFused,wire_key x.1,Option.bind_eq_bind,Option.bind_some,
    wire_contexts (n := 17) (by decide) x.2.1,Option.bind_some,
    wire_gates small many (wire_gate .fused) x.2.2.1,Option.bind_some,
    wire_gates small many (wire_roots (n := 17) (by decide)) x.2.2.2.1,Option.bind_some,
    wire_starts small many x.2.2.2.2.1,Option.bind_some,
    wire_carries small many (n := 2) (by decide) x.2.2.2.2.2.1,Option.bind_some,
    wire_gates small many wire_acc x.2.2.2.2.2.2]
  simp only [HayateParentBytes.rotation,gateCount,ite_eq_right many,ite_true,Option.bind_some]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
