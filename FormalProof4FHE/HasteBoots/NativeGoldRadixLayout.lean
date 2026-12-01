module
public import FormalProof4FHE.HasteBoots.NativeGoldRadixComparisonOrigin
@[expose] public section

/-! The original native linear and comparison registries share exactly their
ordered digit and borrow objects. Native reconstruction coefficients interpret
as the trusted radix powers and zero-borrow endpoint constraints. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRadixLayout
open NativeGoldRadixProgram (Context Reached)
open NativeGoldRadixBinding (Config count)
open NativeGoldBlockCode (Stored)
open NativeSharedLookupParent (Oracle)
open NativeFields (Goldilocks)
open NativeFieldRepresentation (goldValue)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

structure Spec {Memory : Type} (ctx : Context) (reached : Reached Memory) : Prop where
  counted : count ctx.input.config = some reached.bound.geometry.digits
  linear : reached.assembly.linear.val = ctx.input.source :: reached.assembly.registry.val
  linearCount : reached.assembly.linear.val.length = 2*reached.bound.geometry.digits.val+2
  registryCount : reached.assembly.registry.val.length = 2*reached.bound.geometry.digits.val+1

theorem radix {Memory : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result) :
    Spec ctx reached := by
  have actual := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result computed
  have binding := NativeGoldRadixBinding.binding_origin ctx.parent ctx.input world reached.bound actual.1
  have geometry := NativeGoldRadixBinding.geometry_spec ctx.input reached.bound.geometry binding.1
  have assembled := NativeGoldRadixConstruction.assemble_spec ctx.input reached.bound ctx.proof.borrowRoots reached.assembly actual.2.1
  have registryCount : reached.assembly.registry.val.length = 2*reached.bound.geometry.digits.val+1 := by
    rw [assembled.2.2.2.1,List.length_append,geometry.2.1,assembled.2.1]
    simp only [NativeGoldPbsParameters.publicSources,List.length_map,assembled.1]
    omega
  have linear : reached.assembly.linear.val = ctx.input.source :: reached.assembly.registry.val := by
    rw [assembled.2.2.1,assembled.2.2.2.1]
  exact ⟨geometry.1,linear,by rw [linear,List.length_cons,registryCount],registryCount⟩

def linearSource {Memory : Type} {ctx : Context} {reached : Reached Memory} (spec : Spec ctx reached)
    (index : Fin (2*reached.bound.geometry.digits.val+2)) : Oracle Stored :=
  reached.assembly.linear.val.get (Fin.cast spec.linearCount.symm index)

def comparisonSource {Memory : Type} {ctx : Context} {reached : Reached Memory} (spec : Spec ctx reached)
    (index : Fin (2*reached.bound.geometry.digits.val+1)) : Oracle Stored :=
  reached.assembly.registry.val.get (Fin.cast spec.registryCount.symm index)

theorem input_source {Memory : Type} {ctx : Context} {reached : Reached Memory} (spec : Spec ctx reached) :
    linearSource spec DecompositionLinear.input = ctx.input.source := by
  unfold linearSource
  simp only [List.get_eq_getElem]
  simp [spec.linear,DecompositionLinear.input]

theorem comparison_source {Memory : Type} {ctx : Context} {reached : Reached Memory} (spec : Spec ctx reached)
    (index : Fin (2*reached.bound.geometry.digits.val+1)) :
    comparisonSource spec index = linearSource spec ⟨index.val+1,by have := index.isLt; omega⟩ := by
  unfold comparisonSource linearSource
  simp only [List.get_eq_getElem]
  simp [spec.linear]

def relationValues (relations : NativeGoldLinearWire.Relations) : List (List (Goldilocks × ℕ)) :=
  relations.val.map (fun relation => relation.val.map (fun term => (goldValue term.1,term.2.val)))

theorem relations_value (config : Config) (digits : NativeUsizeMessage.Usize)
    (counted : count config = some digits) (out : NativeGoldLinearWire.Relations)
    (computed : NativeGoldRadixConstruction.relations config = some out) :
    relationValues out = (DecompositionLinear.relations (d := digits.val) (NativeGoldPbsDigits.radix config.bits : Goldilocks)).map
      (List.map (fun term => (term.1,term.2.val))) := by
  unfold NativeGoldRadixConstruction.relations at computed
  rw [counted] at computed
  simp only [Option.bind_some] at computed
  obtain ⟨terms,termsAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨reconstruction,reconstructionAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨first,firstAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨last,lastAt,same⟩ := Option.map_eq_some_iff.mp rest
  cases same
  have reconstructionEq := NativeGoldNttRelationData.vector_spec _ _ reconstructionAt
  have termsEq := NativeGoldRadixConstruction.termsFrom_value _ _ _ _ _ termsAt
  have radixSmall := (NativeGoldRadixComparison.count_enough config digits counted).2.1
  have radixValue : goldValue (NativePrimeRequest.goldWord (NativeGoldPbsDigits.radix config.bits)) =
      (NativeGoldPbsDigits.radix config.bits : Goldilocks) := by
    unfold goldValue
    rw [NativePrimeRequest.goldWord_exact _ radixSmall]
  rw [radixValue,NativeGoldRadixConstruction.fieldTerms_power] at termsEq
  simp only [relationValues,List.map_cons,List.map_nil,reconstructionEq,List.map_ofFn,Function.comp_def,
    DecompositionLinear.relations,DecompositionLinear.reconstruction,DecompositionLinear.input,
    DecompositionLinear.firstBorrow,DecompositionLinear.lastBorrow,DecompositionLinear.borrow,
    DecompositionLinear.digit,NativeGoldArithmetic.neg_value,termsEq,
    NativeGoldPbsValidation.checked_spec _ _ firstAt,NativeGoldPbsValidation.checked_spec _ _ lastAt]
  simp only [show goldValue 1 = (1 : Goldilocks) from rfl,one_mul,Nat.zero_add,Nat.add_zero]
  rw [show 2*digits.val+1 = digits.val+1+digits.val by omega]
  simp only [Fin.val_zero]

def Facts {Memory : Type} (ctx : Context) (reached : Reached Memory) : Prop :=
  Spec ctx reached ∧ relationValues reached.relations =
    (DecompositionLinear.relations (d := reached.bound.geometry.digits.val) (NativeGoldPbsDigits.radix ctx.input.config.bits : Goldilocks)).map
      (List.map (fun term => (term.1,term.2.val)))

theorem facts {Memory : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result) :
    Facts ctx reached := by
  have layout := radix ctx single batch memory world reached result computed
  have actual := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result computed
  exact ⟨layout,relations_value ctx.input.config reached.bound.geometry.digits layout.counted reached.relations actual.2.2.1⟩

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (∀ receipt ∈ prior.prior.radix.receipts,
      Facts
        (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before)
        receipt.reached) ∧
    Facts reached.context reached.radix := by
  let original := ConstructedGoldClassicalStandardEntry.original ctx
  let radix := original.monomial.accumulator.radix
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin original memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin original.monomial memory world prior.prior prior.context _ keySwitch.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin original.monomial.accumulator memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have facts := ConstructedGoldClassicalRadixEntry.initialized radix memory world prior.prior.prior prior.prior.shape prior.prior.ntt prior.prior.radix accumulator.1
  have native := NativeGoldKeySwitchProgram.program_origin (ConstructedGoldClassicalKeySwitchEntry.nativeContext original prior)
    radix.ntt.single radix.ntt.batch prior.progress.memory world reached _ keySwitch.2
  refine ⟨?_,NativeGoldRadixLayout.facts reached.context radix.ntt.single radix.ntt.batch reached.product.progress.memory
    world reached.radix reached.lookup native.radix⟩
  intro receipt member
  have checked := facts.2.2.2.2 receipt member
  exact NativeGoldRadixLayout.facts
    (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput radix).runtime receipt.before)
    radix.ntt.single radix.ntt.batch receipt.memory world receipt.reached receipt.lookup checked.2.1

end
end FormalProof4FHE.HasteBoots.NativeGoldRadixLayout
