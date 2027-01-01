module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortCodec

@[expose] public section
/-! Read Goldilocks elements, optional indices and all 64 bytes of each borrowed commitment. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Value)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open NativeRootMessage (Digest)
open WhirProofBytes (Vec)
open NativeUsizeMessage (Usize)
open HayateDeferredStages (Slot tables queries original ntt)
open HayateDeferredLayout (Source)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α β : Type} {n : Nat} {p : HayateReadRows.Plan n} {u : Source p}
    {raw : Datum} {val₀ : Value α} {xs : List Datum} {ys : List (Value α)}

def indexCell : FieldCodec α where
  get
    | .bits x => some (.word x)
    | _ => none
  put
    | .word x => .bits x
    | _ => .vacant
  restore := by intro d x h; split at h <;> cases h; rfl

def primeCell : FieldCodec α where
  get
    | .data 5 none [.bits x] => some (.word x)
    | _ => none
  put
    | .word x => .data 5 none [.bits x]
    | _ => .vacant
  restore := by intro d x h; split at h <;> cases h; rfl

def optionalCell : FieldCodec α where
  get
    | .data 169 (some 0) [] => some (.variant 0 [])
    | .data 169 (some 1) [.bits x] => some (.variant 1 [.word x])
    | _ => none
  put
    | .variant 0 [] => .data 169 (some 0) []
    | .variant 1 [.word x] => .data 169 (some 1) [.bits x]
    | _ => .vacant
  restore := by intro d x h; split at h <;> cases h <;> rfl

theorem index_valid (x : Fin n) : (indexCell (α := α)).Valid (Values.word x) := rfl

theorem prime_valid (x : Fin n) : (primeCell (α := α)).Valid (Values.word x) := rfl

theorem optional_valid (x : Option Usize) :
    (optionalCell (α := α)).Valid (Values.optional x) := by cases x <;> rfl

def rootCell : FieldCodec α where
  get
    | .data 70 none [d] => do
      let bytes ← idBytes d
      return .fields [.bytes bytes]
    | _ => none
  put
    | .fields [.bytes bs] => .data 70 none [.data 3 none [.array (bs.map Datum.bits)]]
    | _ => .vacant
  restore := by
    intro d x h
    split at h <;> try contradiction
    obtain ⟨bs,read,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    rw [bytes_of_decode read]

theorem bits_exact (bs : List Nat) :
    (bs.map Datum.bits).mapM Datum.bits? = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,List.mapM_cons,Datum.bits?,Option.bind_eq_bind,Option.bind_some,ih]
    rfl

theorem root_valid (d : Digest) : (rootCell (α := α)).Valid (Values.item d) := by
  have small : ((List.ofFn d).map Fin.val).all (fun b => decide (b < 256)) = true := by
    apply List.all_eq_true.mpr
    intro b mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    exact decide_eq_true x.isLt
  simp only [FieldCodec.Valid,rootCell,Values.item,Values.digest,idBytes,bits_exact,
    Option.bind_eq_bind,Option.bind_some,List.length_map,List.length_ofFn,beq_self_eq_true,
    small,Bool.and_true,ite_true]
  rfl

theorem roots_valid (ds : List Digest) :
    (rootCell (α := α)).sequence.Valid (Values.roots ds) := by
  apply FieldCodec.Valid.sequence
  intro x h
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
  exact root_valid d

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
