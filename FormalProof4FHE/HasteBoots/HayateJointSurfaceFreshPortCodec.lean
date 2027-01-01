module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortBound

@[expose] public section
/-! Parse Rust fields and vectors and recover every input cell from a successful read. -/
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

structure FieldCodec (α : Type) where
  get : Datum → Option (Value α)
  put : Value α → Datum
  restore : ∀ {d x}, get d = some x → put x = d

variable {codec : FieldCodec α}

def FieldCodec.Valid (f : FieldCodec α) (x : Value α) := f.get (f.put x) = some x

theorem FieldCodec.restore_list (read : xs.mapM codec.get = some ys) :
    ys.map codec.put = xs := by
  induction xs generalizing ys with
  | nil => cases read; rfl
  | cons d ds ih =>
    rw [List.mapM_cons] at read
    obtain ⟨x,one,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨zs,tail,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    rw [List.map_cons,codec.restore one,ih tail]

theorem FieldCodec.valid_list (valid : ∀ x ∈ ys, codec.Valid x) :
    (ys.map codec.put).mapM codec.get = some ys := by
  induction ys with
  | nil => rfl
  | cons x xs ih =>
    have first := valid x List.mem_cons_self
    have rest := ih (fun z h => valid z (List.mem_cons_of_mem _ h))
    rw [List.map_cons,List.mapM_cons,show codec.get (codec.put x) = some x from first,
      Option.bind_eq_bind,Option.bind_some,rest]
    rfl

def FieldCodec.sequence (f : FieldCodec α) : FieldCodec α where
  get
    | .vector xs => Value.fields <$> xs.mapM f.get
    | _ => none
  put
    | .fields ys => .vector (ys.map f.put)
    | _ => .vacant
  restore := by
    intro d x h
    cases d <;> try contradiction
    obtain ⟨zs,read,eq⟩ := Option.map_eq_some_iff.mp h
    subst x
    exact congrArg Datum.vector (FieldCodec.restore_list read)

theorem FieldCodec.Valid.sequence (valid : ∀ x ∈ ys, codec.Valid x) :
    codec.sequence.Valid (.fields ys) := by
  change Value.fields <$> (ys.map codec.put).mapM codec.get = some (.fields ys)
  rw [FieldCodec.valid_list valid]
  rfl

theorem FieldCodec.vec {f : β → Value α} (valid : ∀ z, codec.Valid (f z)) (v : Vec β) :
    codec.sequence.Valid (Values.vec f v) := by
  apply FieldCodec.Valid.sequence
  intro x h
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
  exact valid z

def fieldPair (tag : Nat) (f g : FieldCodec α) : FieldCodec α where
  get
    | .data n none [a,b] => do
      if n = tag then return .fields [← f.get a,← g.get b] else none
    | _ => none
  put
    | .fields [x,y] => .data tag none [f.put x,g.put y]
    | _ => .vacant
  restore := by
    intro d x h
    split at h <;> try contradiction
    split at h <;> try contradiction
    obtain ⟨a,one,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,two,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    subst_vars
    simp only [f.restore one,g.restore two]

theorem pair_valid {f g : FieldCodec α} {a b : Value α}
    (tag : Nat) (one : f.Valid a) (two : g.Valid b) :
    (fieldPair tag f g).Valid (.fields [a,b]) := by
  simp only [FieldCodec.Valid] at one two
  simp only [FieldCodec.Valid,fieldPair,ite_true,one,Option.bind_eq_bind,Option.bind_some,two]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
