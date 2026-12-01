module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputAncestor
public import FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry
public import FormalProof4FHE.HasteBoots.NativeGoldRoleConstruction
public import FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension
import all Init.Data.String.Defs
@[expose] public section

/-! Marker absence through the actual native v12 public-input and Hadamard
entry. The roles come from native allocations, independently of the
conservative calibration classifier. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPbsPrefixMarker
open NativeGoldClassicalPbsEntry (Expected Proof Runtime)
open NativeGoldPbsSetupWire (Statement)
open NativeGoldKeySwitchInputAncestor (marker marker_pcs marker_zero)
open InputIndexedOracle (World)
open OracleProgram (run)

def roles (bundle : NativeGoldRoleConstruction.Bundle) : NativeGoldPbsParameters.Roles :=
  fun stage => NativeGoldRoleConstruction.parameters bundle (NativeGoldPbsParameters.stages stage)

theorem role_bounds (bundle : NativeGoldRoleConstruction.Bundle)
    (small : ∀ index : Fin 4, (bundle.specification.roles index).width.val ≤ 4 ∧
      (bundle.specification.roles index).numVariables.val ≤ 21) (stage : Fin 17) :
    (roles bundle stage).width.val ≤ 4 ∧ (roles bundle stage).numVariables.val ≤ 21 := by
  let index := ClassicalGoldRoleBundle.roleIndex (NativeGoldPbsParameters.stages stage)
  have fields := NativeGoldRoleConstruction.entry_descriptor bundle index
  change ((NativeGoldRoleConstruction.entry bundle index).initialized.parameters.width.val ≤ 4) ∧
    (NativeGoldRoleConstruction.entry bundle index).initialized.parameters.numVariables.val ≤ 21
  rw [fields.1, fields.2.1]
  exact small index

theorem roles_queries (bundle : NativeGoldRoleConstruction.Bundle)
    (quota : ∀ index, (bundle.specification.roles index).queries.val = 128) (stage : Fin 17) :
    (roles bundle stage).queries.val = 128 :=
  NativeGoldRoleConstruction.queries_128 bundle quota _

private theorem initialized_facts {NttChild RadixChild Memory : Type} (bundle : NativeGoldRoleConstruction.Bundle)
    (profile : NativeGoldProfileWire.Profile) (setup : Expected) (statement : Statement)
    (proof : Proof NttChild RadixChild) (runtime : Runtime) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World)
    (parent : NativeTranscript.Transcript) (inputs : NativeGoldPbsPublicInputs.Output)
    (binding : NativeGoldPbsInnerBinding.Output)
    (keys : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored))
    (built : NativeGoldPbsHadamardContext.Built) (prepared : NativeGoldRelationPreflight.Prepared)
    (machine : NativeGoldSingleZeroVerifier.Machine) (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (query : NativeGoldPcsWire.Query) (terminal : NativeTranscript.Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (profileAt : NativeGoldProfileConstruction.build bundle.specification = .ok profile)
    (executed : (run (NativeGoldClassicalPbsEntry.program profile (roles bundle) setup statement proof runtime choose memory) world).run.1 =
      .entered parent inputs (.entered binding keys built (.verification prepared machine claim query terminal (.done progress))))
    (small : ∀ index : Fin 4, (bundle.specification.roles index).width.val ≤ 4 ∧
      (bundle.specification.roles index).numVariables.val ≤ 21)
    (n : setup.inner.config.n.val = 1024) (lwe : setup.inner.config.lwe.val = 728)
    (switching : setup.inner.ks.roots.val.length ≤ 64) :
    NativeTranscriptFraming.Avoids marker progress.parent ∧
      NativeGoldPbsPublicInputs.build setup.inner.config statement = some inputs ∧
      proof.payload.sources.finalAccumulator.val.length = 2 * setup.inner.config.n.val := by
  let pp := roles bundle
  let execution := NativeGoldClassicalPbsEntry.execution runtime parent
  have outer := NativeGoldClassicalPbsEntry.program_origin profile pp setup statement proof runtime choose memory
    world parent inputs _ executed
  have inner := NativeGoldPbsHadamardEntry.program_origin pp setup.inner statement proof.payload execution choose memory
    world binding keys built _ outer.2.2.2.2.2.2.2
  obtain ⟨length, _, _, _, _, constructed⟩ := inner.2.1
  let input := NativeGoldPbsHadamardEntry.input pp setup.inner proof.payload.sources length
  let native := NativeGoldPbsHadamardEntry.runtime execution binding proof.payload
  have fields := NativeGoldPbsHadamardContext.construct_spec input native built constructed
  have counts := NativeGoldPbsHadamardContext.counts input native built constructed
  have binary : setup.inner.br.roots.val.length ≤ 128 := by
    have exactCount : setup.inner.br.roots.val.length = 2 * built.digits.val := counts.2.2.2.2.1
    have digitBound := counts.2.1
    omega
  have start := NativeGoldKeySwitchInputAncestor.initialized_marker_absent bundle.specification profile world parent profileAt
    outer.2.2.2.1 pp setup.inner statement proof.payload.sources binding inner.1 inputs outer.2.2.2.2.2.2.1 n lwe binary switching
  obtain ⟨capacity, _, width, factors, terms⟩ := NativeGoldPbsHadamardShape.build_spec _ _ _ _ fields.2.2.1
  have widthBound : built.context.shape.width.val ≤ 4 := by
    rw [width]
    exact (role_bounds bundle small 0).1
  have pairBound := counts.2.2.1
  have digitBound := counts.2.1
  have factorBound : built.context.shape.numFactors.val ≤ 2^21 := by rw [factors]; omega
  have shapeSmall : NativeGoldSingleZeroFrameBounds.Small built.context.shape := by
    apply NativeGoldSingleZeroFrameBounds.of_bounds _ widthBound
    · rw [terms, List.length_append, List.length_ofFn, List.length_singleton]
      omega
    · intro term member
      rw [terms] at member
      rcases List.mem_append.mp member with pair | output
      · obtain ⟨index, rfl⟩ := List.mem_ofFn.mp pair
        change 2 ≤ 1024
        decide
      · obtain rfl := List.mem_singleton.mp output
        change 1 ≤ 1024
        decide
  obtain ⟨_, sourceList⟩ := NativeGoldPbsHadamardSources.build_spec _ _ _ _ _ _ fields.2.2.2.1
  have sourceBounds : ∀ source ∈ built.context.sources.val,
      source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    intro source member
    rw [sourceList, NativeGoldPbsHadamardSources.ordered] at member
    obtain ⟨index, same⟩ := List.mem_ofFn.mp member
    rw [← same]
    split
    · exact role_bounds bundle small 1
    · exact role_bounds bundle small 2
  have checked := NativeGoldRelationTranscriptExtension.program_avoiding built.context choose memory world prepared
    machine claim query terminal progress inner.2.2.2 shapeSmall factorBound sourceBounds
    marker (by decide +kernel) (by decide +kernel) marker_zero marker_pcs
  have contextParent : built.context.parent = binding.parent := fields.2.2.2.2.2.1
  rw [contextParent] at checked
  have initial := NativeGoldPbsInnerBinding.start_origin pp setup.inner statement proof.payload.sources parent world binding inner.1
  obtain ⟨_, _, _, count⟩ := initial.2.1
  simp only [NativeGoldPbsInnerBinding.counts, Bool.and_eq_true, decide_eq_true_eq] at count
  exact ⟨start.of_extension checked, outer.2.2.2.2.2.2.1, count.2⟩

theorem initialized {NttChild RadixChild Memory : Type} (bundle : NativeGoldRoleConstruction.Bundle)
    (profile : NativeGoldProfileWire.Profile) (setup : Expected) (statement : Statement)
    (proof : Proof NttChild RadixChild) (runtime : Runtime) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World)
    (parent : NativeTranscript.Transcript) (inputs : NativeGoldPbsPublicInputs.Output)
    (binding : NativeGoldPbsInnerBinding.Output)
    (keys : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored))
    (built : NativeGoldPbsHadamardContext.Built) (prepared : NativeGoldRelationPreflight.Prepared)
    (machine : NativeGoldSingleZeroVerifier.Machine) (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (query : NativeGoldPcsWire.Query) (terminal : NativeTranscript.Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (profileAt : NativeGoldProfileConstruction.build bundle.specification = .ok profile)
    (executed : (run (NativeGoldClassicalPbsEntry.program profile (roles bundle) setup statement proof runtime choose memory) world).run.1 =
      .entered parent inputs (.entered binding keys built (.verification prepared machine claim query terminal (.done progress))))
    (small : ∀ index : Fin 4, (bundle.specification.roles index).width.val ≤ 4 ∧
      (bundle.specification.roles index).numVariables.val ≤ 21)
    (n : setup.inner.config.n.val = 1024) (lwe : setup.inner.config.lwe.val = 728)
    (switching : setup.inner.ks.roots.val.length ≤ 64) :
    NativeTranscriptFraming.Avoids marker progress.parent :=
  (initialized_facts bundle profile setup statement proof runtime choose memory world parent inputs binding keys built prepared
    machine claim query terminal progress profileAt executed small n lwe switching).1

def nttItems (bundle : NativeGoldRoleConstruction.Bundle)
    (proof : Proof NativeGoldNttRelationWire.Proof NativeGoldRadixProgram.Proof) : List NativeGoldPbsNttLoop.Item :=
  (((NativeGoldPbsParameters.publicSources (roles bundle 0) proof.payload.sources.coefficients).val.zip
    (NativeGoldPbsParameters.publicSources (roles bundle 1) proof.payload.sources.evaluations).val).zip proof.payload.ntt.val)

theorem ntt_avoiding {Memory : Type} (bundle : NativeGoldRoleConstruction.Bundle)
    (proof : Proof NativeGoldNttRelationWire.Proof NativeGoldRadixProgram.Proof) (runtime : Runtime)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (world : World)
    (shape : NativeGoldNttRelationWire.Shape) (before after : NativeGoldPbsNttLoop.Progress Memory)
    (constructed : NativeGoldNttRelationWire.construct runtime.tables (roles bundle 0) 1024 = some shape)
    (executed : (run (NativeGoldPbsNttLoop.loop runtime.tables shape runtime.fieldFuel batch runtime.workerFuel 0
      (nttItems bundle proof) before) world).run.1 = .done after)
    (small : ∀ index : Fin 4, (bundle.specification.roles index).width.val ≤ 4 ∧
      (bundle.specification.roles index).numVariables.val ≤ 21)
    (valid : NativeTranscriptFraming.Avoids marker before.parent) :
    NativeTranscriptFraming.Avoids marker after.parent := by
  have native := NativeGoldNttRelationWire.construct_spec runtime.tables (roles bundle 0) 1024 shape constructed
  have items : ∀ item ∈ nttItems bundle proof,
      (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
      (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21) := by
    intro item present
    have pair := List.of_mem_zip (List.of_mem_zip present).1
    obtain ⟨first, _, firstAt⟩ := List.mem_map.mp pair.1
    obtain ⟨second, _, secondAt⟩ := List.mem_map.mp pair.2
    constructor
    · rw [← firstAt]
      exact role_bounds bundle small 0
    · rw [← secondAt]
      exact role_bounds bundle small 1
  exact valid.of_extension (NativeGoldNttFullExtension.loop_avoiding runtime.tables shape runtime.fieldFuel batch
    runtime.workerFuel 0 (nttItems bundle proof) before world after executed
    (by rw [native.2.1]; exact (role_bounds bundle small 0).1) (by rw [native.1]; decide +kernel)
    items marker NativeGoldKeySwitchInputAncestor.marker_ntt NativeGoldKeySwitchInputAncestor.marker_batch)


structure Context (Memory : Type) where
  bundle : NativeGoldRoleConstruction.Bundle
  setup : Expected
  statement : Statement
  proof : Proof NativeGoldNttRelationWire.Proof NativeGoldRadixProgram.Proof
  runtime : Runtime
  single : NativeGoldPcsProgram.Scheduler Memory
  batch : NativeGoldBatchPcsProgram.Scheduler Memory
  lookupFuel : ℕ
  equalityFuel : ℕ
  scalarFuel : ℕ

structure Reached (Memory : Type) where
  inputs : NativeGoldPbsPublicInputs.Output
  hadamard : NativeGoldPbsHadamardContext.Built
  ntt : NativeGoldPbsNttLoop.Progress Memory
  radix : NativeGoldPbsRadixLoop.Progress Memory

open OracleProgram (Program bind)

def radixInput {Memory : Type} (ctx : Context Memory) : NativeGoldPbsRadixLoop.Input :=
  ⟨roles ctx.bundle, ctx.setup.inner, ctx.proof.payload.sources, ctx.proof.payload.decomposition,
    ⟨ctx.runtime.tables, ctx.lookupFuel, ctx.equalityFuel, ctx.scalarFuel, ctx.runtime.fieldFuel, ctx.runtime.workerFuel⟩⟩

noncomputable def afterNtt {Memory : Type} (ctx : Context Memory) (inputs : NativeGoldPbsPublicInputs.Output)
    (built : NativeGoldPbsHadamardContext.Built) : NativeGoldPbsNttLoop.Result Memory → Program (Option (Reached Memory))
  | .done ntt => bind (NativeGoldPbsRadixLoop.loop (radixInput ctx) ctx.single ctx.batch 0 2
      ⟨ntt.parent, ntt.memory, []⟩) (fun result => match result with
      | .done radix => .pure (some ⟨inputs, built, ntt, radix⟩)
      | _ => .pure none)
  | _ => .pure none

noncomputable def afterHadamard {Memory : Type} (ctx : Context Memory) :
    NativeGoldClassicalPbsEntry.Outcome Memory → Program (Option (Reached Memory))
  | .entered _ inputs (.entered _ _ built (.verification _ _ _ _ _ (.done progress))) =>
      match NativeGoldNttRelationWire.construct ctx.runtime.tables (roles ctx.bundle 0) 1024 with
      | none => .pure none
      | some shape => bind (NativeGoldPbsNttLoop.loop ctx.runtime.tables shape ctx.runtime.fieldFuel ctx.batch
          ctx.runtime.workerFuel 0 (nttItems ctx.bundle ctx.proof) ⟨progress.parent, progress.memory, []⟩)
          (afterNtt ctx inputs built)
  | _ => .pure none

noncomputable def program {Memory : Type} (ctx : Context Memory) (memory : Memory) : Program (Option (Reached Memory)) :=
  match NativeGoldProfileConstruction.build ctx.bundle.specification with
  | .error _ => .pure none
  | .ok profile => bind (NativeGoldClassicalPbsEntry.program profile (roles ctx.bundle) ctx.setup ctx.statement
      ctx.proof ctx.runtime ctx.single memory) (afterHadamard ctx)

private theorem ntt_origin {Memory : Type} (ctx : Context Memory) (inputs : NativeGoldPbsPublicInputs.Output)
    (built : NativeGoldPbsHadamardContext.Built) (world : World) (past : NativeGoldPbsNttLoop.Result Memory)
    (reached : Reached Memory) (executed : (run (afterNtt ctx inputs built past) world).run.1 = some reached) :
    past = .done reached.ntt ∧ reached.inputs = inputs ∧ reached.hadamard = built ∧
    (run (NativeGoldPbsRadixLoop.loop (radixInput ctx) ctx.single ctx.batch 0 2
      ⟨reached.ntt.parent, reached.ntt.memory, []⟩) world).run.1 = .done reached.radix := by
  cases past with
  | done ntt =>
    simp only [afterNtt, OracleProgram.run_bind, ObservationReplay.run_bind] at executed
    cases radixAt : (run (NativeGoldPbsRadixLoop.loop (radixInput ctx) ctx.single ctx.batch 0 2
      ⟨ntt.parent, ntt.memory, []⟩) world).run.1 <;>
      simp only [radixAt, run, CanonicalTranscriptSampler.run_pure] at executed
    case done radix =>
      cases executed
      exact ⟨rfl, rfl, rfl, radixAt⟩
    all_goals cases executed
  | stopped => cases executed

theorem program_facts {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (reached : Reached Memory) (executed : (run (program ctx memory) world).run.1 = some reached)
    (small : ∀ index : Fin 4, (ctx.bundle.specification.roles index).width.val ≤ 4 ∧
      (ctx.bundle.specification.roles index).numVariables.val ≤ 21)
    (n : ctx.setup.inner.config.n.val = 1024) (lwe : ctx.setup.inner.config.lwe.val = 728)
    (switching : ctx.setup.inner.ks.roots.val.length ≤ 64) (bits : ctx.setup.inner.config.brBits.val ≤ 20) :
    NativeTranscriptFraming.Avoids marker reached.radix.parent ∧
      NativeGoldPbsPublicInputs.build ctx.setup.inner.config ctx.statement = some reached.inputs ∧
      ctx.proof.payload.sources.finalAccumulator.val.length = 2 * ctx.setup.inner.config.n.val := by
  unfold program at executed
  cases profileAt : NativeGoldProfileConstruction.build ctx.bundle.specification with
  | error => rw [profileAt] at executed; cases executed
  | ok profile =>
    simp only [profileAt, OracleProgram.run_bind, ObservationReplay.run_bind] at executed
    generalize initialAt : (run (NativeGoldClassicalPbsEntry.program profile (roles ctx.bundle) ctx.setup ctx.statement
      ctx.proof ctx.runtime ctx.single memory) world).run.1 = initial at executed
    unfold afterHadamard at executed
    split at executed
    next parent inputs binding keys built prepared machine claim query terminal progress =>
      have initialProof := initialized_facts ctx.bundle profile ctx.setup ctx.statement ctx.proof ctx.runtime ctx.single memory
        world parent inputs binding keys built prepared machine claim query terminal progress profileAt initialAt small n lwe switching
      cases shapeAt : NativeGoldNttRelationWire.construct ctx.runtime.tables (roles ctx.bundle 0) 1024 with
      | none => simp only [shapeAt, run, CanonicalTranscriptSampler.run_pure] at executed; cases executed
      | some shape =>
        simp only [shapeAt, OracleProgram.run_bind, ObservationReplay.run_bind] at executed
        have origin := ntt_origin ctx inputs built world _ reached executed
        have ntt := ntt_avoiding ctx.bundle ctx.proof ctx.runtime ctx.batch world shape
          ⟨progress.parent, progress.memory, []⟩ reached.ntt shapeAt origin.1 small initialProof.1
        have radix := NativeGoldKeySwitchInputAncestor.radix_loop_marker_absent (radixInput ctx) ctx.single ctx.batch 0 2
          ⟨reached.ntt.parent, reached.ntt.memory, []⟩ reached.radix world origin.2.2.2 bits
          (role_bounds ctx.bundle small 3) (role_bounds ctx.bundle small 5) ntt
        exact ⟨radix, origin.2.1.symm ▸ initialProof.2.1, initialProof.2.2⟩
    next => cases executed

theorem program_marker_absent {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (reached : Reached Memory) (executed : (run (program ctx memory) world).run.1 = some reached)
    (small : ∀ index : Fin 4, (ctx.bundle.specification.roles index).width.val ≤ 4 ∧
      (ctx.bundle.specification.roles index).numVariables.val ≤ 21)
    (n : ctx.setup.inner.config.n.val = 1024) (lwe : ctx.setup.inner.config.lwe.val = 728)
    (switching : ctx.setup.inner.ks.roots.val.length ≤ 64) (bits : ctx.setup.inner.config.brBits.val ≤ 20) :
    NativeTranscriptFraming.Avoids marker reached.radix.parent :=
  (program_facts ctx memory world reached executed small n lwe switching bits).1


end FormalProof4FHE.HasteBoots.NativeGoldPbsPrefixMarker
