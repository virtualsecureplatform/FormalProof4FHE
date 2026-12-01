module
public import FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut
@[expose] public section

/-! Original radix registry slots borrow the original allocated source role,
including digit slices and all borrow roots. No role is selected from a hash. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles
open NativePrefixCodec (Vector)
open NativeSharedLookupParent (Oracle)
open NativeGoldBlockCode (Stored)
open NativeBrakedownContext (Parameters)
open ClassicalGoldRoleBundle (parameters)
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def Uniform (registry : Vector (Oracle Stored)) (pp : Parameters Stored) : Prop :=
  ∀ source ∈ registry.val, source.parameters = pp

private theorem public_parameters (pp : Parameters Stored) (roots : Vector NativeRootMessage.Digest)
    (source : Oracle Stored) (member : source ∈ (NativeGoldPbsParameters.publicSources pp roots).val) :
    source.parameters = pp := by
  obtain ⟨root,_,same⟩ := List.mem_map.mp member
  cases same
  rfl

theorem assemble (input : NativeGoldRadixBinding.Input) (bound : NativeGoldRadixBinding.Bound)
    (roots : Vector NativeRootMessage.Digest) (out : NativeGoldRadixConstruction.Assembly)
    (computed : NativeGoldRadixConstruction.assemble input bound roots = some out)
    (pp : Parameters Stored) (digits : Uniform input.digits pp) (borrow : input.borrow = pp) :
    Uniform out.registry pp := by
  have original := NativeGoldRadixConstruction.assemble_spec input bound roots out computed
  intro source member
  rw [original.2.2.2.1,List.mem_append] at member
  rcases member with digit | borrowed
  · exact digits source digit
  · rw [original.2.1] at borrowed
    exact (public_parameters input.borrow roots source borrowed).trans borrow

theorem initialized_blind {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ∀ receipt ∈ prior.prior.radix.receipts,
      Uniform receipt.reached.assembly.registry (parameters ctx.monomial.accumulator.radix.ntt.bundle .coefficients) := by
  let radix := ctx.monomial.accumulator.radix
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin ctx.monomial memory world prior.prior prior.context _ keySwitch.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin ctx.monomial.accumulator memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have sources := ConstructedGoldClassicalRadixEntry.initialized_sources radix memory world prior.prior.prior prior.prior.shape prior.prior.ntt
    prior.prior.radix accumulator.1
  have actual := ConstructedGoldClassicalRadixEntry.initialized radix memory world prior.prior.prior prior.prior.shape prior.prior.ntt
    prior.prior.radix accumulator.1
  intro receipt member
  have original := sources receipt member
  have checked := actual.2.2.2.2 receipt member
  have native := NativeGoldRadixProgram.program_origin (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput radix).runtime receipt.before)
    radix.ntt.single radix.ntt.batch receipt.memory world receipt.reached receipt.lookup checked.2.1
  apply assemble receipt.call.input receipt.reached.bound receipt.call.proof.borrowRoots receipt.reached.assembly native.2.1
    (parameters radix.ntt.bundle .coefficients)
  · intro source present
    rw [original.2.2.2.2] at present
    exact public_parameters _ _ source (List.mem_of_mem_drop (List.mem_of_mem_take present))
  · exact original.2.1

theorem initialized_key {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    Uniform reached.radix.assembly.registry (parameters ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients) := by
  let original := ctx.monomial.accumulator.radix.ntt
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) original.single original.batch prior.progress.memory world reached _ actual.2
  have context := NativeGoldKeySwitchProgram.radixContext_spec (nativeContext ctx prior) reached.product reached.context native.context
  have radix := NativeGoldRadixProgram.program_origin reached.context original.single original.batch reached.product.progress.memory world reached.radix reached.lookup native.radix
  apply assemble reached.context.input reached.radix.bound reached.context.proof.borrowRoots reached.radix.assembly radix.2.1
    (parameters original.bundle .finalCoefficients)
  · intro source present
    rw [context.2.2.2.2.2.1] at present
    exact public_parameters _ _ source (List.mem_of_mem_take present)
  · exact context.2.2.2.1

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (∀ receipt ∈ prior.prior.radix.receipts, Uniform receipt.reached.assembly.registry (parameters ctx.bundle .coefficients)) ∧
      Uniform reached.radix.assembly.registry (parameters ctx.bundle .finalCoefficients) := by
  exact ⟨initialized_blind (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed,
    initialized_key (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles
