module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderWireSetup

@[expose] public section
/-! Serialize the normalized v16 and v17 statements in the field order of their Rust records. -/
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

def wireCipher (mask body : Datum) : Option Bytes := do
  let a ← wireVec wireRaw mask
  let b ← wireRaw body
  return a ++ b

def gateCell : (v : Version) → Gate v → Datum
  | .fused,x => .data 129 none [headerArray linkCell x.1.1.1,linkCell x.1.1.2,
      headerArray linkCell x.1.2.1,linkCell x.1.2.2,headerArray linkCell x.2.1,linkCell x.2.2]
  | .prefixed,x => .data 49 none [headerArray linkCell x.1.1.1,linkCell x.1.1.2,
      headerArray linkCell x.1.2,headerArray linkCell x.2.1,linkCell x.2.2]

def wireGate : Version → HeaderField
  | .fused,.data 129 none [la,lb,ra,rb,oa,ob] => do
    let l ← wireCipher la lb
    let r ← wireCipher ra rb
    let o ← wireCipher oa ob
    return (l ++ r) ++ o
  | .prefixed,.data 49 none [ia,ib,table,oa,ob] => do
    let i ← wireCipher ia ib
    let t ← wireVec wireRaw table
    let o ← wireCipher oa ob
    return (i ++ t) ++ o
  | _,_ => none

theorem wire_mask : EncodesField (wireVec wireRaw) (headerArray linkCell)
    HayateStatementWords.mask := wire_array wire_raw (by decide)

theorem wire_table : EncodesField (wireVec wireRaw) (headerArray linkCell)
    HayateStatementWords.table := wire_array wire_raw (by decide)

theorem wire_acc : EncodesField (wireVec wireRaw) (headerArray linkCell)
    HayateStatementWords.accumulator := wire_array wire_raw (by decide)

theorem wire_cipher (x : Cipher) :
    wireCipher (headerArray linkCell x.1) (linkCell x.2) =
      some (HayateStatementWords.cipher.encode x) := by
  rw [wireCipher,wire_mask x.1,Option.bind_eq_bind,Option.bind_some,wire_raw x.2]
  rfl

theorem wire_gate (v : Version) :
    EncodesField (wireGate v) (gateCell v) (HayateStatementWords.gate v) := by
  intro x
  cases v
  · rw [gateCell,wireGate,wire_cipher x.1.1,Option.bind_eq_bind,Option.bind_some,
      wire_cipher x.1.2,Option.bind_some,wire_cipher x.2]
    rfl
  rw [gateCell,wireGate,wire_cipher x.1.1,Option.bind_eq_bind,Option.bind_some,
    wire_table x.1.2,Option.bind_some,wire_cipher x.2]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
