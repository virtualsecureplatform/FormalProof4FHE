module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderWireFused

@[expose] public section
/-! In v17, the gate array includes the lookup table and there is no initial-root vector. -/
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

def prefixedFields (x : Primary .prefixed k) : List Datum :=
  [.bits 17,.bits k,.bits 6,keyCell x.1,headerArray stampCell x.2.1,
    headerArray (gateCell .prefixed) x.2.2.1,headerArray (headerArray rootWord) x.2.2.2.1,
    headerArray (headerArray rootWord) x.2.2.2.2.2.1,
    headerArray (headerArray linkCell) x.2.2.2.2.2.2]

def wirePrefixed : List Datum → Option Bytes
  | [.bits 17,.bits k,.bits 6,setup,contexts,statements,coeff,carry,acc] => do
    let s ← wireKey setup
    let ids ← wireVec wireStamp contexts
    let gs ← wireVec (wireGate .prefixed) statements
    let cs ← wireVec (wireVec wireRoot) coeff
    let hs ← wireVec (wireVec wireRoot) carry
    let as₀ ← wireVec (wireVec wireRaw) acc
    return (ordinal 17 ++ ordinal k ++ ordinal 6) ++
      (s ++ ([0] ++ (ids ++ (gs ++ (cs ++ (hs ++ as₀))))))
  | _ => none

theorem wire_prefixed (x : Primary .prefixed k) (small : k ≤ 1024) :
    wirePrefixed (prefixedFields x) = some ((HayateParentBytes.rotation .prefixed k small).encode x) := by
  have many : ¬ direct .prefixed k := fun h => by cases h.1
  rw [prefixedFields,wirePrefixed,wire_key x.1,Option.bind_eq_bind,Option.bind_some,
    wire_contexts (n := 17) (by decide) x.2.1,Option.bind_some,
    wire_gates small many (wire_gate .prefixed) x.2.2.1,Option.bind_some,
    wire_gates small many (wire_roots (n := 17) (by decide)) x.2.2.2.1,Option.bind_some,
    wire_carries small many (n := 2) (by decide) x.2.2.2.2.2.1,Option.bind_some,
    wire_gates small many wire_acc x.2.2.2.2.2.2]
  simp only [HayateParentBytes.rotation,HayatePayload.prefixed,HayateFixedBytes.prefixed,
    NativePrefixCodec.product,starts_none,List.nil_append,gateCount,ite_eq_right many,
    ite_eq_right (show Version.prefixed ≠ .fused from by decide),Option.bind_some]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
