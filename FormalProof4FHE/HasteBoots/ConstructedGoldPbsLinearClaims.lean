module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsLinearOpening
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound
public import FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck
public import FormalProof4FHE.HasteBoots.NativeGoldNttLinkMeaning
@[expose] public section

/-! The three linear relations of the final key-switch radix stage at the
common query of the linear check, on the history candidate tables of
`ConstructedGoldPbsRadixSplit`.

`residual input digits` is the flat table
`-input + ∑ i : Fin 13, 32^i * digits i` of the reconstruction relation.

Claimed (`relation_at_query`): for an accepted standard-entry run and views
of all 28 linear openings in a history, none with an opening error, the
native packed fold at the common query of the linear check vanishes on the
reconstruction residual of the candidate tables of the input root and the
thirteen coefficient roots, on the candidate table of borrow root 0 and on
the candidate table of borrow root 13.

Not claimed: that the residual tables themselves vanish (this needs the
compression-miss event of the common query, not treated here); any
probability bound; any statement about the comparison lookup. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsLinearClaims
open ConstructedGoldPbsLinearOpening (Opened Error)
open ConstructedGoldPbsRadixSplit (source sources)
open ConstructedGoldClassicalExtractionOrigin (entry)
open ConstructedGoldClassicalStandardEntry (original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldTailSource (fold)
open NativeGoldLinearFieldCheck (value)
open NativeFieldRepresentation (goldValue)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- Flat residual table of the radix-32 reconstruction relation. -/
def residual (input : ℕ → Fin 4 → Goldilocks) (digits : Fin 13 → ℕ → Fin 4 → Goldilocks) : ℕ → Fin 4 → Goldilocks :=
  fun cell lane => -input cell lane + ∑ i : Fin 13, (32 : Goldilocks)^i.val * digits i cell lane

/-- The native packed fold of the reconstruction residual is the residual of the folds. -/
theorem fold_residual (pairs : List Pair) (input : ℕ → Fin 4 → Goldilocks) (digits : Fin 13 → ℕ → Fin 4 → Goldilocks) :
    fold 4 pairs (residual input digits) 0 =
      -fold 4 pairs input 0 + ∑ i : Fin 13, (32 : Goldilocks)^i.val • fold 4 pairs (digits i) 0 := by
  have flat : residual input digits = -input + ∑ i : Fin 13, (32 : Goldilocks)^i.val • digits i := by
    funext cell lane
    simp only [residual,Pi.add_apply,Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have negated : fold 4 pairs (-input) = -fold 4 pairs input := map_neg (NativeGoldNttLinkMeaning.foldLinear 4 pairs) input
  rw [flat,NativeGoldNttLinkMeaning.fold_add,NativeGoldNttLinkMeaning.fold_weighted,negated]
  simp only [Pi.add_apply,Pi.neg_apply,Finset.sum_apply,Pi.smul_apply]

/-- A proof row whose field values are the entries of `folded` is read by the
linear check as `folded`. -/
theorem value_fold (proof : NativeGoldLinearWire.Proof) (slot : ℕ) (row : NativeLookupRequestWire.Row)
    (found : proof.values.val[slot]? = some row) (folded : Fin 4 → Goldilocks)
    (same : row.val.map goldValue = List.ofFn folded) :
    (fun lane : Fin 4 => value proof slot lane.val) = folded := by
  funext lane
  have length : row.val.length = 4 := by simpa only [List.length_map,List.length_ofFn] using congrArg List.length same
  have inside : lane.val < row.val.length := by rw [length]; exact lane.isLt
  have entry := congrArg (fun list : List Goldilocks => list[lane.val]?) same
  simp only [List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some,List.getElem?_ofFn,Fin.is_lt,↓reduceDIte,
    Fin.eta] at entry
  rw [NativeGoldLinearFieldCheck.value_row proof slot row found,List.getElem?_eq_getElem inside,Option.getD_some]
  exact Option.some.inj entry

/-- The accepted identity check at lane width four. -/
theorem checked_four (width : NativeUsizeMessage.Usize) (four : width.val = 4) (relations : NativeGoldLinearWire.Relations)
    (proof : NativeGoldLinearWire.Proof) (accepted : NativeGoldLinearWire.check width relations proof = true) :
    ∀ relation ∈ NativeGoldRadixLayout.relationValues relations,
      PackedLinear.evaluate relation (fun source => fun lane : Fin 4 => value proof source lane.val) = 0 := by
  obtain ⟨size,bound⟩ := width
  change size = 4 at four
  subst four
  exact NativeGoldLinearFieldCheck.checked ⟨4,bound⟩ relations proof accepted

/-- Without opening errors, the three linear relations hold at the common
query on the folds of the history candidate tables. -/
theorem relation_at_query {Memory : Type} {dummy : Digest} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    {history : List Observation}
    (opened : ∀ slot : Fin 28, Opened dummy (original ctx) world prior reached history slot.val)
    (right : ∀ slot, ¬Error (opened slot)) :
    fold 4 reached.radix.linearWork.compression.pairs
        (residual (source ctx.bundle dummy world history (nativeContext (original ctx) prior).front.input.proof.input)
          (sources ctx.bundle dummy world history (nativeContext (original ctx) prior).front.input.proof.coefficients.val)) 0 = 0 ∧
      fold 4 reached.radix.linearWork.compression.pairs
        (sources ctx.bundle dummy world history (count := 14)
          (nativeContext (original ctx) prior).front.input.proof.decomposition.borrowRoots.val 0) 0 = 0 ∧
      fold 4 reached.radix.linearWork.compression.pairs
        (sources ctx.bundle dummy world history (count := 14)
          (nativeContext (original ctx) prior).front.input.proof.decomposition.borrowRoots.val (Fin.last 13)) 0 = 0 := by
  let base := original ctx
  let single := base.monomial.accumulator.radix.ntt.single
  let batch := base.monomial.accumulator.radix.ntt.batch
  let pairs := reached.radix.linearWork.compression.pairs
  have digits := ConstructedGoldPbsIncrementSplit.standard_digits ctx memory world prior reached work progress computed
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin base memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext base prior) single batch prior.progress.memory world reached _ outer.2
  have facts := NativeGoldRadixProgram.initialized reached.context single batch reached.product.progress.memory world
    reached.radix reached.lookup native.radix
  have counted := ConstructedGoldPbsLinearOpening.count base memory world prior reached work progress computed
  have geometry : reached.radix.bound.geometry.digits.val = 13 := by
    have first := facts.2.2.2.2.2
    have second := counted.2.2
    omega
  have layout := (NativeGoldRadixLayout.initialized_standard ctx memory world prior reached work progress computed).2.2
  have bits := (ConstructedGoldClassicalLinearStoppingBound.canonical ctx memory world prior reached work progress computed).2
  rw [geometry,bits,show NativeGoldPbsDigits.radix 5 = 32 from rfl,Nat.cast_ofNat] at layout
  have opening := ConstructedGoldPbsLinearOpening.roots (dummy := dummy) (history := history) (ctx := base) memory work progress
    computed digits
  let V : ℕ → Fin 4 → Goldilocks := fun slot lane => value reached.context.proof.linear slot lane.val
  have folds : ∀ slot : Fin 28, V slot.val =
      fold 4 pairs (source ctx.bundle dummy world history (opened slot).receipt.call.source.root) 0 := fun slot =>
    value_fold _ _ _ (opened slot).value _
      (ConstructedGoldPbsLinearOpening.claim memory work progress computed (opened slot) (right slot))
  have width : reached.radix.linearWork.bound.first.parameters.width.val = 4 := by
    have head := (NativeGoldLinearWire.binding_origin _ _ _ world _ facts.2.2.2.2.1.binding).1
    have same : reached.radix.linearWork.bound.first.parameters = (entry base).initialized.parameters :=
      ConstructedGoldPbsLinearOpening.source_parameters base memory world prior reached work progress computed _
        (List.mem_of_mem_head? head)
    rw [same]
    exact (ClassicalGoldRoleBundle.stage_geometry ctx.bundle .finalCoefficients).2.1
  have zero : ∀ relation ∈ NativeGoldRadixLayout.relationValues reached.radix.relations,
      PackedLinear.evaluate relation V = 0 :=
    checked_four _ width reached.radix.relations reached.context.proof.linear facts.2.2.2.2.1.check
  rw [layout] at zero
  have each : ∀ relation ∈ DecompositionLinear.relations (d := 13) (32 : Goldilocks),
      PackedLinear.evaluate relation (fun index => V index.val) = 0 := fun relation member => by
    rw [← NativeGoldLinearFieldCheck.evaluate_indices]
    exact zero _ (List.mem_map_of_mem member)
  have first := each (DecompositionLinear.reconstruction 32) List.mem_cons_self
  have second := each [(1,DecompositionLinear.firstBorrow)] (List.mem_cons_of_mem _ List.mem_cons_self)
  have third := each [(1,DecompositionLinear.lastBorrow)] (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have inputAt : V 0 = fold 4 pairs (source ctx.bundle dummy world history (nativeContext base prior).front.input.proof.input) 0 := by
    have folded := folds ⟨0,by decide⟩
    rw [opening.1 (opened ⟨0,by decide⟩)] at folded
    exact folded
  have digitAt : ∀ i : Fin 13, V (i.val+1) = fold 4 pairs
      (sources ctx.bundle dummy world history (nativeContext base prior).front.input.proof.coefficients.val i) 0 := by
    intro i
    have folded := folds ⟨1+i.val,by have := i.isLt; omega⟩
    rw [opening.2.1 i.val i.isLt (opened ⟨1+i.val,by have := i.isLt; omega⟩)] at folded
    rw [Nat.add_comm]
    exact folded
  have borrowAt : ∀ j : Fin 14, V (14+j.val) = fold 4 pairs
      (sources ctx.bundle dummy world history (nativeContext base prior).front.input.proof.decomposition.borrowRoots.val j) 0 := by
    intro j
    have folded := folds ⟨14+j.val,by have := j.isLt; omega⟩
    rw [opening.2.2 j.val j.isLt (opened ⟨14+j.val,by have := j.isLt; omega⟩)] at folded
    exact folded
  have reconstructed : ∀ lane, -V 0 lane + ∑ i : Fin 13, (32 : Goldilocks)^i.val * V (i.val+1) lane = 0 := fun lane =>
    (DecompositionLinear.reconstruction_evaluate (32 : Goldilocks) (fun index : Fin (2*13+2) => V index.val) lane).symm.trans
      (congrFun first lane)
  have firstZero : V 14 = 0 := by
    simp only [PackedLinear.evaluate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,one_smul,add_zero] at second
    exact second
  have lastZero : V 27 = 0 := by
    simp only [PackedLinear.evaluate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,one_smul,add_zero] at third
    exact third
  refine ⟨?_,(borrowAt 0).symm.trans firstZero,(borrowAt (Fin.last 13)).symm.trans lastZero⟩
  rw [fold_residual,← inputAt]
  funext lane
  simp only [Pi.add_apply,Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  rw [← reconstructed lane]
  exact congrArg _ (Finset.sum_congr rfl (fun i _ => by rw [digitAt i]))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsLinearClaims
