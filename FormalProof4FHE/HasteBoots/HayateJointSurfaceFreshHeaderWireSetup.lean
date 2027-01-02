module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderWireScalars

@[expose] public section
/-! Check fixed public parameters and read both setup components from the submitted tuple. -/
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

def switchCell (sw : Switching) : Datum :=
  .data 68 none [.data 243 none [.bits 1024,.bits 728,.bits 5,.bits 1],
    stampCell sw.1,headerArray rootWord sw.2]

def keyCell (s : HayateSetupBytes.Setup) : Datum :=
  .data 21 none [.data 47 none [.bits 1024,.bits 728,.bits 8,.bits 5,.bits 1,.bits 1],
    .data 67 none [headerArray rootWord s.1,stampCell s.2.1,.bits 1024,.bits 728,.bits 8],
    switchCell s.2.2,.data 69 (some 0) []]

def wireSwitch : HeaderField
  | .data 68 none [.data 243 none [.bits 1024,.bits 728,.bits 5,.bits 1],id₀,roots] => do
    let id₁ ← wireStamp id₀
    let keys ← wireVec wireRoot roots
    return HayateSetupBytes.params [1024,728,5,1] ++ (id₁ ++ keys)
  | _ => none

def wireKey : HeaderField
  | .data 21 none [.data 47 none [.bits 1024,.bits 728,.bits 8,.bits 5,.bits 1,.bits 1],
      .data 67 none [roots,id₀,.bits 1024,.bits 728,.bits 8],sw,.data 69 (some 0) []] => do
    let keys ← wireVec wireRoot roots
    let id₁ ← wireStamp id₀
    let switching ← wireSwitch sw
    return HayateSetupBytes.params [1024,728,8,5,1,1] ++
      (keys ++ (id₁ ++ (HayateSetupBytes.params [1024,728,8] ++ switching)))
  | _ => none

theorem wire_switch : EncodesField wireSwitch switchCell HayateSetupBytes.switching := by
  intro sw
  rw [switchCell,wireSwitch,wire_stamp sw.1,Option.bind_eq_bind,Option.bind_some,
    wire_roots (n := 13) (by decide) sw.2]
  rfl

theorem wire_key : EncodesField wireKey keyCell HayateSetupBytes.setup := by
  intro s
  rw [keyCell,wireKey,wire_roots (n := 16) (by decide) s.1,Option.bind_eq_bind,Option.bind_some,
    wire_stamp s.2.1,Option.bind_some,wire_switch s.2.2]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
