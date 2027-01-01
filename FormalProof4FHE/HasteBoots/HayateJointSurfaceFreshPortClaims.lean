module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortWords

@[expose] public section
/-! Reconstruct the complete original stage claims, matrix queries, table order, NTT options and Lift row maps. -/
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

def layoutCell : FieldCodec α := fieldPair 176 indexCell optionalCell.sequence
def matrixCell : FieldCodec α := fieldPair 268 indexCell primeCell.sequence
def matrixPairCell : FieldCodec α := fieldPair 150 matrixCell matrixCell

theorem row_valid (x : HayateDeferredBytes.Layout) :
    (layoutCell (α := α)).Valid (Values.row x) :=
  pair_valid 176 (index_valid x.1) (FieldCodec.vec optional_valid x.2)

theorem layout_valid (q : NativeBatch.Input p) :
    (layoutCell (α := α)).sequence.Valid (Values.rows q) := by
  rw [Values.rows]
  split
  · apply FieldCodec.Valid.sequence
    intro x h
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp h
    exact row_valid row
  rfl

theorem matrix_valid (x : HayateDeferredBytes.Matrix) :
    (matrixCell (α := α)).Valid (Values.matrix x) := by
  apply pair_valid (f := indexCell) (g := primeCell.sequence) 268 (a := .word 8) (b := .fields ((List.ofFn x).map Values.word)) rfl
  apply FieldCodec.Valid.sequence
  intro v h
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
  exact prime_valid z

theorem matrices_valid (x : HayateDeferredBytes.Pair) :
    (matrixPairCell (α := α)).Valid (Values.matrices x) :=
  pair_valid 150 (matrix_valid x.1) (matrix_valid x.2)

def tablesCell : FieldCodec α := indexCell.sequence
def queriesCell : FieldCodec α := matrixPairCell.sequence.sequence
def responsesCell : FieldCodec α := primeCell.sequence.sequence.sequence

def claimCell : FieldCodec α where
  get
    | .data 171 none [ids,qs,vs,t] => do
      return .fields [← tablesCell.get ids,← queriesCell.get qs,← responsesCell.get vs,
        ← optionalCell.get t]
    | _ => none
  put
    | .fields [ids,qs,vs,t] => .data 171 none [tablesCell.put ids,queriesCell.put qs,
        responsesCell.put vs,optionalCell.put t]
    | _ => .vacant
  restore := by
    intro d x h
    split at h <;> try contradiction
    obtain ⟨a,one,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,two,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨c,three,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨t,four,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    simp only [tablesCell.restore one,queriesCell.restore two,responsesCell.restore three,
      optionalCell.restore four]

theorem claim_valid (u : Source p) (i : Slot u) :
    (claimCell (α := α)).Valid (Values.stage u i) := by
  have ids : (tablesCell (α := α)).Valid (.fields ((tables u i).map Values.word)) := by
    apply FieldCodec.Valid.sequence
    intro v h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact index_valid z
  have qs : (queriesCell (α := α)).Valid (Values.vec (Values.vec Values.matrices) (queries u i)) :=
    FieldCodec.vec (FieldCodec.vec matrices_valid) _
  have vs : (responsesCell (α := α)).Valid
      (Values.vec (Values.vec (Values.vec Values.word)) (HayateDeferredStages.original u i)) :=
    FieldCodec.vec (FieldCodec.vec (FieldCodec.vec prime_valid)) _
  have extra := optional_valid (α := α) (ntt u i)
  unfold FieldCodec.Valid at ids qs vs extra
  simp only [FieldCodec.Valid,Values.stage,claimCell,ids,qs,vs,extra,Option.bind_eq_bind,
    Option.bind_some]
  rfl

theorem claims_valid (u : Source p) :
    (claimCell (α := α)).sequence.Valid (Values.stages u) := by
  apply FieldCodec.Valid.sequence
  intro v h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact claim_valid u i

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
