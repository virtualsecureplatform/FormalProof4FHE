module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderWireVectors

@[expose] public section
/-! Recover exact little-endian words and the two distinct 64-byte wrappers in public arguments. -/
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

def wireRaw (cell : Datum) : Option Bytes := (linkWord cell).map WhirProofBytes.word.encode

def stampCell (d : Digest) : Datum :=
  .data 3 none [.array (((List.ofFn d).map Fin.val).map Datum.bits)]

def wireStamp (cell : Datum) : Option Bytes :=
  (idBytes cell).map fun xs => xs.map fun x => ⟨x % 256,Nat.mod_lt _ (by decide)⟩

def wireRoot : HeaderField
  | .data 70 none [d] => wireStamp d
  | _ => none

theorem wire_raw : EncodesField wireRaw linkCell WhirProofBytes.word := by
  intro x
  rw [wireRaw,link_word]
  rfl

theorem wire_stamp : EncodesField wireStamp stampCell NativeByteCodec.digest := by
  intro d
  have small : ((List.ofFn d).map Fin.val).all (fun b => decide (b < 256)) = true := by
    apply List.all_eq_true.mpr
    intro b mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    exact decide_eq_true x.isLt
  simp only [wireStamp,stampCell,idBytes,bits_exact,Option.bind_eq_bind,Option.bind_some,
    List.length_map,List.length_ofFn,beq_self_eq_true,small,Bool.and_true,ite_true,
    Option.map_some,NativeByteCodec.digest_encode]
  simp only [List.map_map,Function.comp_def]
  have eq : (fun x : Fin 256 => (⟨x.val % 256,Nat.mod_lt _ (by decide)⟩ : Fin 256)) = id :=
    funext fun x => Fin.ext (Nat.mod_eq_of_lt x.isLt)
  rw [eq,List.map_id]

theorem root_stamp (d : Digest) : rootWord d = .data 70 none [stampCell d] := rfl

theorem wire_root : EncodesField wireRoot rootWord NativeByteCodec.digest := by
  intro d
  rw [root_stamp,wireRoot,wire_stamp d]

theorem wire_roots (fit : n < 2^64) :
    EncodesField (wireVec wireRoot) (headerArray (n := n) rootWord)
      (HayateSetupBytes.roots n fit) := wire_array wire_root fit

theorem wire_contexts (fit : n < 2^64) :
    EncodesField (wireVec wireStamp) (headerArray (n := n) stampCell)
      (HayateSetupBytes.roots n fit) := wire_array wire_stamp fit

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
