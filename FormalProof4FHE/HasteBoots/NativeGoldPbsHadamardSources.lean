module
public import FormalProof4FHE.HasteBoots.NativeSharedLookupParent
public import Batteries.Data.List.Interleave
@[expose] public section

/-! The original canonical PBS factor array: each evaluation/key pair in
ascending order, then the final evaluation. Parameters are retained with
each source; equality of roots never identifies parameter objects. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources
open NativeUsizeMessage (Usize)
open NativePrefixCodec (Vector)
open NativeBrakedownContext (Parameters)
open NativeSharedLookupParent (Oracle)
open NativeRootMessage (Digest)

def ordered {A : Type} (count : ℕ) (evaluation : Fin (count+1) → A) (key : Fin count → A) : List A :=
  List.ofFn (fun slot : Fin (2*count+1) =>
    if even : slot.val % 2 = 0 then evaluation ⟨slot.val/2,by omega⟩
    else key ⟨slot.val/2,by omega⟩)

private theorem paired_interleave {A : Type} (count : ℕ) (evaluation key : Fin count → A) :
    (List.ofFn (fun index => [evaluation index,key index])).flatten =
      (List.ofFn evaluation).interleave (List.ofFn key) := by
  induction count with
  | zero => simp only [List.ofFn_zero,List.flatten_nil,List.nil_interleave]
  | succ count ih =>
      simp only [List.ofFn_succ,List.flatten_cons,List.cons_append,List.nil_append,
        List.cons_interleave]
      rw [ih]

theorem native_order {A : Type} (count : ℕ) (evaluation : Fin (count+1) → A) (key : Fin count → A) :
    ordered count evaluation key =
      (List.ofFn (fun index : Fin count => [evaluation index.castSucc,key index])).flatten ++
        [evaluation (Fin.last count)] := by
  rw [paired_interleave,ordered,←List.interleave_ofFn_ofFn_odd,List.ofFn_succ']
  simp only [List.concat_eq_append]
  exact List.interleave_append_left (by simp only [List.length_ofFn]; exact Nat.le_refl _) _

theorem ordered_length {A : Type} (count : ℕ) (evaluation : Fin (count+1) → A) (key : Fin count → A) :
    (ordered count evaluation key).length = 2*count+1 := List.length_ofFn

theorem ordered_evaluation {A : Type} (count : ℕ) (evaluation : Fin (count+1) → A) (key : Fin count → A)
    (index : Fin (count+1)) :
    (ordered count evaluation key)[2*index.val]? = some (evaluation index) := by
  have inside : 2*index.val < 2*count+1 := by have := index.isLt; omega
  simp only [ordered,List.getElem?_ofFn,dite_eq_left inside]
  have even : 2*index.val % 2 = 0 := by omega
  simp only [dite_eq_left even]
  congr 1
  apply congrArg evaluation
  apply Fin.ext
  change (2*index.val)/2 = index.val
  omega

theorem ordered_key {A : Type} (count : ℕ) (evaluation : Fin (count+1) → A) (key : Fin count → A)
    (index : Fin count) :
    (ordered count evaluation key)[2*index.val+1]? = some (key index) := by
  have inside : 2*index.val+1 < 2*count+1 := by have := index.isLt; omega
  simp only [ordered,List.getElem?_ofFn,dite_eq_left inside]
  have odd : (2*index.val+1) % 2 ≠ 0 := by omega
  simp only [dite_eq_right odd]
  congr 1
  apply congrArg key
  apply Fin.ext
  change (2*index.val+1)/2 = index.val
  omega

def build {C : Type} (count : Usize) (evaluation key : Parameters C)
    (evaluationRoots keyRoots : Vector Digest) : Option (Vector (Oracle C)) :=
  if checked : evaluationRoots.val.length = count.val+1 ∧ keyRoots.val.length = count.val ∧ 2*count.val+1 < 2^64 then
    some ⟨ordered count.val
      (fun index => ⟨evaluation,evaluationRoots.val.get ⟨index.val,by rw [checked.1]; exact index.isLt⟩⟩)
      (fun index => ⟨key,keyRoots.val.get ⟨index.val,by rw [checked.2.1]; exact index.isLt⟩⟩),by
        rw [ordered_length]
        exact checked.2.2⟩
  else none

theorem build_spec {C : Type} (count : Usize) (evaluation key : Parameters C)
    (evaluationRoots keyRoots : Vector Digest) (sources : Vector (Oracle C))
    (computed : build count evaluation key evaluationRoots keyRoots = some sources) :
    ∃ checked : evaluationRoots.val.length = count.val+1 ∧ keyRoots.val.length = count.val ∧ 2*count.val+1 < 2^64,
      sources.val = ordered count.val
        (fun index => ⟨evaluation,evaluationRoots.val.get ⟨index.val,by rw [checked.1]; exact index.isLt⟩⟩)
        (fun index => ⟨key,keyRoots.val.get ⟨index.val,by rw [checked.2.1]; exact index.isLt⟩⟩) := by
  unfold build at computed
  split at computed
  · rename_i checked
    cases Option.some.inj computed
    exact ⟨checked,rfl⟩
  · contradiction

theorem source_count {C : Type} (count : Usize) (evaluation key : Parameters C)
    (evaluationRoots keyRoots : Vector Digest) (sources : Vector (Oracle C))
    (computed : build count evaluation key evaluationRoots keyRoots = some sources) :
    sources.val.length = 2*count.val+1 := by
  obtain ⟨_,actual⟩ := build_spec count evaluation key evaluationRoots keyRoots sources computed
  rw [actual,ordered_length]

theorem evaluation_getter {C : Type} (count : Usize) (evaluation key : Parameters C)
    (evaluationRoots keyRoots : Vector Digest) (sources : Vector (Oracle C))
    (computed : build count evaluation key evaluationRoots keyRoots = some sources) (index : Fin (count.val+1)) :
    ∃ source, sources.val[2*index.val]? = some source ∧ source.parameters = evaluation ∧
      evaluationRoots.val[index.val]? = some source.root := by
  obtain ⟨checked,actual⟩ := build_spec count evaluation key evaluationRoots keyRoots sources computed
  rw [actual,ordered_evaluation]
  exact ⟨_,rfl,rfl,List.getElem?_eq_getElem (by rw [checked.1]; exact index.isLt)⟩

theorem key_getter {C : Type} (count : Usize) (evaluation key : Parameters C)
    (evaluationRoots keyRoots : Vector Digest) (sources : Vector (Oracle C))
    (computed : build count evaluation key evaluationRoots keyRoots = some sources) (index : Fin count.val) :
    ∃ source, sources.val[2*index.val+1]? = some source ∧ source.parameters = key ∧
      keyRoots.val[index.val]? = some source.root := by
  obtain ⟨checked,actual⟩ := build_spec count evaluation key evaluationRoots keyRoots sources computed
  rw [actual,ordered_key]
  exact ⟨_,rfl,rfl,List.getElem?_eq_getElem (by rw [checked.2.1]; exact index.isLt)⟩

end FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources
