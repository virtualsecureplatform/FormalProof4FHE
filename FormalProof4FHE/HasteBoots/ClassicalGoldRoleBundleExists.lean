module
public import FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle
@[expose] public section

/-! Non-vacuity of `ClassicalGoldRoleBundle.Bundle`: the calibrated Goldilocks
descriptor with 544 queries per role is admitted, prepares four plans, and its
four cold-cache constructor runs complete in six ticks and allocate. Table
construction is derived symbolically from an executed root search; only the
root search, preflight and parameter checks are evaluated. This is a logical
existence statement, not a Rust/heap/physical refinement. -/
namespace FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundleExists
open ClassicalGoldDescriptor (Specification Plan Plans prepare admitted invocations)
open NativeGoldBlockCodeProgram (Request Config Completed rawRoot tick)
open NativeGoldBlockCodeLayout (Layout preflight logSize store)
open NativeGoldEncodedParameters (Header Initialized)
open NativeGoldParameterStore (Entry)
open ConcreteNTTGoldTable (Table newTable)
open ConstructedGoldConstructorSetup (advance jobs job)
open ConstructedGoldObjectSetup (Job allocate)

/-- An executed Goldilocks root search of admissible size yields a complete table. -/
theorem newTable_created (logSize answer : ℕ) (large : ¬2^logSize < 16)
    (rooted : ConcreteNTTInitializedRootConstruction.goldilocks logSize = .root answer) :
    ∃ table, newTable logSize = .created table := by
  have valid : 1 < ConcreteNTTPlanRootPowers.goldilocksDivisor.val := by decide
  let state := ConcreteNTTDiv64Initialization.buildState ConcreteNTTPlanRootPowers.goldilocksDivisor valid
  have initialized : ConcreteNTTDiv64Initialization.new ConcreteNTTPlanRootPowers.goldilocksDivisor = .initialized state := by
    simp only [ConcreteNTTDiv64Initialization.new,dite_eq_left valid]
    rfl
  have correct := ConcreteNTTDiv64Initialization.initialize_correct ConcreteNTTPlanRootPowers.goldilocksDivisor valid
  have constructed : ConcreteNTTInitializedRootConstruction.construct state logSize = .root answer := by
    change ConcreteNTTInitializedRootConstruction.newRoot ConcreteNTTPlanRootPowers.goldilocksDivisor logSize = _ at rooted
    simpa only [ConcreteNTTInitializedRootConstruction.newRoot,initialized] using rooted
  have domain : 3 ≤ state.divisor.val := by change 3 ≤ NativeFields.goldilocksModulus; decide
  have wordResult : ConcreteNTTWordRootConstruction.construct state.divisor.val logSize = .root answer := by
    rw [← ConcreteNTTInitializedRootConstruction.construct_eq state correct logSize domain]
    exact constructed
  have bound := ConcreteNTTWordRootConstruction.construct_root_lt state.divisor.val logSize answer domain
    state.divisor.isLt wordResult
  have canonical : (ConcreteNTTInitializedSearch.word answer).val < state.divisor.val := by
    rw [ConcreteNTTInitializedSearch.word_value answer (bound.trans state.divisor.isLt)]
    exact bound
  have positive : 0 < 2^logSize := Nat.pow_pos (by decide)
  obtain ⟨powers,built,_,_⟩ := ConcreteNTTRootPowerArray.build_correct state correct (2*2^logSize)
    (ConcreteNTTInitializedSearch.word answer) (by omega) canonical
  have rootPowers : ConcreteNTTPlanRootPowers.goldilocks logSize =
      .prepared ⟨state,ConcreteNTTInitializedSearch.word answer,powers⟩ := by
    simp only [ConcreteNTTPlanRootPowers.goldilocks,initialized,large,↓reduceIte,
      ConcreteNTTPlanRootPowers.goldilocks_prime_gate,ConcreteNTTPlanRootPowers.finish,constructed,built]
  obtain ⟨tables,twiddles,_⟩ := ConcreteNTTConstructedTwiddles.goldilocks_after_prefix logSize _ rootPowers
  let plan := ConcreteNTTGoldPlan.assemble logSize
    ⟨⟨state,ConcreteNTTInitializedSearch.word answer,powers⟩,tables.forward,tables.inverse⟩
  have degree := (ConcreteNTTConstructedTwiddles.goldilocks_prefix_domain logSize _ rootPowers).2.1
  have created : newTable logSize = .created ⟨plan.root,plan⟩ := by
    simp only [newTable,ConcreteNTTGoldPlan.goldilocks,ite_eq_left degree,
      ConcreteNTTConstructedTwiddles.goldilocks,rootPowers,twiddles,plan]
  exact ⟨_,created⟩

/-- A cold-cache constructor run completes in exactly six ticks. -/
theorem advance_six (request : Request) (layout : Layout) (table : Table)
    (ready : preflight request.message request.block request.blowup = .ok layout)
    (built : newTable (logSize layout) = .created table) :
    (advance request 6 {}).phase = .done ⟨layout,table,store layout (rawRoot table.root)⟩ := by
  simp [advance,tick,ready,built,ConcreteNTTCacheLookup.lookup,ConcreteNTTGoldCapturedAttempt.run,
    ConcreteNTTGoldCache.publish,ConcreteNTTGoldCacheRCU.capture]

/-- The literal parameter checks succeed whenever their three gates hold. -/
theorem build_ok (header : Header) (code : NativeGoldBlockCode.Stored)
    (basic : NativeBrakedownParameters.basic (NativeGoldEncodedParameters.retain header code) = true)
    (shape : NativeBrakedownParameters.codeShape NativeGoldBlockCode.description
      (NativeGoldEncodedParameters.retain header code) = true)
    (fits : NativeBrakedownParameters.allocations NativeGoldBlockCode.description
      (NativeGoldEncodedParameters.retain header code)) :
    ∃ initialized, NativeGoldEncodedParameters.build header code = .ok initialized := by
  obtain ⟨table,rows,blocks,width,linear,tree,doubled⟩ := fits
  unfold NativeGoldEncodedParameters.build
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨_,rfl⟩
    | exact absurd basic ‹_›
    | exact absurd table ‹_›
    | exact absurd (And.intro rows (And.intro blocks width)) ‹_›
    | exact absurd (And.intro rows linear) ‹_›
    | exact absurd (And.intro tree doubled) ‹_›

/-- The parameter checks never read the stored domain root. -/
theorem build_root_irrelevant (header : Header) (layout : Layout) (root : NativeFieldRepresentation.GoldWord)
    (checked : (NativeGoldEncodedParameters.build header (store layout 0)).isOk = true) :
    ∃ initialized, NativeGoldEncodedParameters.build header (store layout root) = .ok initialized := by
  cases executed : NativeGoldEncodedParameters.build header (store layout 0) with
  | error error => rw [executed] at checked; cases checked
  | ok initialized =>
    have spec := NativeGoldEncodedParameters.build_spec header _ initialized executed
    have basic := spec.basic
    have shape := spec.shape
    have fits := spec.fits
    rw [spec.retained] at basic shape fits
    exact build_ok header (store layout root) basic shape fits

/-- Evaluated part of one role: preflight, root search and parameter checks. -/
def ready (plan : Plan) : Bool :=
  match preflight plan.request.message plan.request.block plan.request.blowup with
  | .error _ => false
  | .ok layout =>
    decide (¬2^(logSize layout) < 16) &&
    (match ConcreteNTTInitializedRootConstruction.goldilocks (logSize layout) with
      | .root _ => true
      | _ => false) &&
    (NativeGoldEncodedParameters.build plan.header (store layout 0)).isOk

/-- A ready role's six-tick cold constructor run yields initialized parameters. -/
theorem finish_six (plan : Plan) (checked : ready plan = true) :
    ∃ initialized, NativeGoldParameterInitialization.finish plan.header (advance plan.request 6 {}) =
      some (.ok initialized) := by
  unfold ready at checked
  cases prepared : preflight plan.request.message plan.request.block plan.request.blowup with
  | error error => rw [prepared] at checked; cases checked
  | ok layout =>
    rw [prepared] at checked
    cases rooted : ConcreteNTTInitializedRootConstruction.goldilocks (logSize layout) with
    | noRoot => simp [rooted] at checked
    | assertionFailure => simp [rooted] at checked
    | root answer =>
      simp only [rooted,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at checked
      obtain ⟨table,built⟩ := newTable_created (logSize layout) answer checked.1 rooted
      obtain ⟨initialized,parameters⟩ := build_root_irrelevant plan.header layout (rawRoot table.root) checked.2
      refine ⟨initialized,?_⟩
      simp only [NativeGoldParameterInitialization.finish,advance_six plan.request layout table prepared built,
        parameters]

/-- Four ready roles allocate in canonical order from the empty store. -/
theorem allocate_six (plans : Plans) (source : ready plans.source = true) (helper : ready plans.helper = true)
    (finalSource : ready plans.finalSource = true) (finalHelper : ready plans.finalHelper = true) :
    ∃ entries, allocate [] (jobs (invocations plans fun _ => 6)) = some (.ok entries) := by
  obtain ⟨first,one⟩ := finish_six plans.source source
  obtain ⟨second,two⟩ := finish_six plans.helper helper
  obtain ⟨third,three⟩ := finish_six plans.finalSource finalSource
  obtain ⟨fourth,four⟩ := finish_six plans.finalHelper finalHelper
  refine ⟨[⟨plans.source.request,plans.source.header,advance plans.source.request 6 {},first⟩,
    ⟨plans.helper.request,plans.helper.header,advance plans.helper.request 6 {},second⟩,
    ⟨plans.finalSource.request,plans.finalSource.header,advance plans.finalSource.request 6 {},third⟩,
    ⟨plans.finalHelper.request,plans.finalHelper.header,advance plans.finalHelper.request 6 {},fourth⟩],?_⟩
  simp only [invocations,jobs,job,List.map_cons,List.map_nil,allocate,
    NativeGoldParameterStore.allocate,one,two,three,four,Option.map_some,Except.map]
  rfl

/-- The calibrated classical Goldilocks descriptor: 544 queries in every role. -/
def calibrated : Specification :=
  ⟨.brakedown,![⟨19,4,544,some 9,some 4⟩,⟨21,3,544,some 10,some 4⟩,
    ⟨9,4,544,some 4,some 4⟩,⟨11,3,544,some 5,some 4⟩],2,none⟩

theorem calibrated_queries (index : Fin 4) : (calibrated.roles index).queries.val = 544 := by
  fin_cases index <;> rfl

theorem calibrated_admitted : admitted calibrated = true := by decide +kernel

theorem calibrated_ready : (match prepare calibrated with
    | .error _ => false
    | .ok plans => ready plans.source && ready plans.helper && ready plans.finalSource && ready plans.finalHelper) =
      true := by decide +kernel

/-- A complete construction bundle exists for the calibrated descriptor. -/
theorem exists_calibrated : ∃ bundle : ClassicalGoldRoleBundle.Bundle,
    bundle.specification = calibrated ∧ bundle.steps = fun _ => 6 := by
  have checked := calibrated_ready
  cases prepared : prepare calibrated with
  | error error => rw [prepared] at checked; cases checked
  | ok plans =>
    rw [prepared] at checked
    simp only [Bool.and_eq_true] at checked
    obtain ⟨entries,allocated⟩ := allocate_six plans checked.1.1.1 checked.1.1.2 checked.1.2 checked.2
    exact ⟨⟨calibrated,plans,prepared,calibrated_admitted,fun _ => 6,entries,allocated⟩,rfl,rfl⟩

/-- Theorems quantified over construction bundles are not vacuous. -/
theorem nonempty : Nonempty ClassicalGoldRoleBundle.Bundle :=
  let ⟨bundle,_⟩ := exists_calibrated
  ⟨bundle⟩

/-- A chosen calibrated bundle; its data are fixed only up to the existence proof. -/
noncomputable def witness : ClassicalGoldRoleBundle.Bundle := Classical.choose exists_calibrated

theorem witness_specification : witness.specification = calibrated := (Classical.choose_spec exists_calibrated).1

theorem witness_steps : witness.steps = fun _ => 6 := (Classical.choose_spec exists_calibrated).2

theorem witness_queries (index : Fin 4) : (witness.specification.roles index).queries.val = 544 := by
  rw [witness_specification]
  exact calibrated_queries index

end FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundleExists
