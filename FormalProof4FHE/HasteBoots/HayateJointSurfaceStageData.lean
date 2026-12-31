module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceOpenings
public import FormalProof4FHE.HasteBoots.HayateStageReceipt

@[expose] public section
/-! Recover the four full stage columns. Each registered schedule uses a transformed stage, which rules out ambiguity between an absent list and a present all-empty list. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls
open NativeRootMessage (Digest)
open WhirProofBytes (Vec)
open NativeUsizeMessage (Usize)
open NativeBatch.Engine (Context)
open HayateDeferredStages (Slot tables queries original ntt)
open HayateDeferredLayout (Source)
open HayateStageOrder (Same)
open HayateLocations (Version)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 28000
set_option exponentiation.threshold 1024

variable {α β : Type} {n : ℕ} {p : HayateReadRows.Plan n} {b : Bool} {v : Version} {k : ℕ}
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface)
open HayateRustRun (Effects)
open HayateRustVerifiers (params setup gates)
open ByteOracle.Xof.Deferred (Request)
open Notice.Headers.Session (geometry)
open NativeTranscript (Transcript)
open Wire.Replay (Cursor)
variable {S : Type} {m : Model α} {fx : Effects α S} {f : Span α S} {i : Entry}
    {q : ByteOracle.Xof.Deferred.Request n} {a : Setup} {w : World}
    {pf : Vectors.Proof} {t : Cursor} {x y : Transcript} {c : Call α}

open HayateDeferredLayout (at_index sub)
open HayateDeferredBytes (Transforms)
open HayateStageReceipt (Transformed main_used key_used)
open HayateStageView (raw)
namespace Values

theorem matrix_injective : Function.Injective (matrix (α := α)) := by
  intro u v h
  have e : (List.ofFn u).map word = (List.ofFn v).map (word (α := α)) := by
    simpa only [matrix,Value.fields.injEq,List.cons.injEq,and_true,true_and] using h
  exact List.ofFn_injective ((List.map_injective_iff.mpr word_injective) e)

theorem matrices_injective : Function.Injective (matrices (α := α)) := by
  rintro ⟨a,b⟩ ⟨x,y⟩ h
  simpa [matrices,matrix_injective.eq_iff] using h

def column (i : ℕ) (x : Value α) := Value.fields ((elements x).map (·.get i))

variable (u : Source p) (ok : HayateDeferredStages.Valid u b)

theorem table_column :
    column 0 (stages (α := α) u) = vec (vec word) u.claim.1 := by
  apply congrArg Value.fields
  apply List.ext_getElem
  · simp [elements,stages,HayateDeferredStages.count]
  intro i hi hi'
  simp [elements,stages,stage,Value.get,tables,vec]

include ok

theorem query_column :
    column 1 (stages (α := α) u) = vec (vec (vec matrices)) u.claim.2.1 := by
  apply congrArg Value.fields
  apply List.ext_getElem
  · simp [elements,stages,ok.questions]
  intro i hi hi'
  have lt : i < u.claim.2.1.val.length := by simpa using hi'
  simp [elements,stages,stage,Value.get,queries,sub,at_index _ _ _ lt]

theorem value_column :
    column 2 (stages (α := α) u) = vec (vec (vec (vec word))) u.claim.2.2 := by
  apply congrArg Value.fields
  apply List.ext_getElem
  · simp [elements,stages,ok.values]
  intro i hi hi'
  have lt : i < u.claim.2.2.val.length := by simpa using hi'
  simp [elements,stages,stage,Value.get,original,sub,at_index _ _ _ lt]

theorem transform_column (t : Transforms) (got : u.transforms = some t) :
    column 3 (stages (α := α) u) = vec optional t := by
  apply congrArg Value.fields
  apply List.ext_getElem
  · simp [elements,stages,ok.ntt t got]
  intro i hi hi'
  have lt : i < t.val.length := by simpa using hi'
  simp [elements,stages,stage,Value.get,ntt,got,at_index _ _ _ lt]

omit ok in
theorem present (used : Transformed (raw u)) : ∃ t, u.transforms = some t := by
  obtain ⟨s,mem,yes⟩ := used
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
  change (ntt u j).isSome = true at yes
  obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp yes
  obtain ⟨t,got,_⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨t,got⟩

theorem fields {q : Source p} (valid : HayateDeferredStages.Valid q b)
    (used : Transformed (raw u)) (same : stages (α := α) u = stages q) :
    u.claim = q.claim ∧ u.transforms = q.transforms := by
  have eu := congrArg registry same
  rw [registered,registered] at eu
  obtain ⟨x,hx⟩ := present u used
  obtain ⟨y,hy⟩ := present q (eu ▸ used)
  have ht := congrArg (column 0) same
  have hq := congrArg (column 1) same
  have hv := congrArg (column 2) same
  have hn := congrArg (column 3) same
  rw [table_column,table_column] at ht
  rw [query_column _ ok,query_column _ valid] at hq
  rw [value_column _ ok,value_column _ valid] at hv
  rw [transform_column _ ok _ hx,transform_column _ valid _ hy] at hn
  refine ⟨Prod.ext (vec_injective (vec_injective word_injective) ht)
    (Prod.ext (vec_injective (vec_injective (vec_injective matrices_injective)) hq)
    (vec_injective (vec_injective (vec_injective (vec_injective word_injective))) hv)),?_⟩
  rw [hx,hy,vec_injective optional_injective hn]

end Values

theorem Admitted.transformed (h : Admitted b v k a w q pf) :
    Transformed (raw (q.stages.source pf)) := by
  rw [h.schedule]
  cases b
  · exact key_used
  exact main_used

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
