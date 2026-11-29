module
public import FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext
public import FormalProof4FHE.HasteBoots.ClassicalGoldStageRegistry
@[expose] public section

/-! Route the canonical arithmetic gate through the original retained source
role allocated by the classical Gold bundle. The full enclosing PBS parent
binding and remaining arithmetic stages are still separate obligations. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext
open NativeUsizeMessage (Usize)
open NativeRootMessage (Digest)
open NativePrefixCodec (Vector)
open NativeSharedLookupParent (Oracle)
open NativeGoldBlockCode (Stored)
open ClassicalGoldRoleBundle (Bundle parameters entry)
open NativeGoldPbsHadamardContext (Runtime Built construct)
noncomputable section

/-- `Config::decomposition` uses n * next_power_of_two(lwe) * 2. -/
def logicalLength : Usize :=
  ⟨NativeBrakedownCalibration.polynomialSize *
    2^(NativeGoldBlockCode.nextLog NativeBrakedownCalibration.lweDimension) * 2,by decide +kernel⟩

theorem logical_length : logicalLength.val = 2097152 := by decide +kernel

def input (bundle : Bundle) (bits : NativeGoldPbsDigits.Bits) (repetitions : Usize)
    (evaluationRoots keyRoots : Vector Digest) : NativeGoldPbsHadamardContext.Input :=
  ⟨bits,logicalLength,repetitions,parameters bundle .coefficients,parameters bundle .evaluations,
    parameters bundle .key,evaluationRoots,keyRoots⟩

theorem geometry (bundle : Bundle) (bits : NativeGoldPbsDigits.Bits) (repetitions : Usize)
    (evaluationRoots keyRoots : Vector Digest) (runtime : Runtime) (built : Built)
    (computed : construct (input bundle bits repetitions evaluationRoots keyRoots) runtime = some built) :
    built.context.shape.numVariables.val = 19 ∧ built.context.shape.width.val = 4 := by
  have spec := NativeGoldPbsHadamardContext.construct_spec _ runtime built computed
  obtain ⟨_,vars,width,_,_⟩ := NativeGoldPbsHadamardShape.build_spec _ _ _ _ spec.2.2.1
  have source := ClassicalGoldRoleBundle.stage_geometry bundle .evaluations
  have coefficients := ClassicalGoldRoleBundle.stage_geometry bundle .coefficients
  rw [vars,width]
  exact ⟨source.1,coefficients.2.1⟩

theorem retained_sources (bundle : Bundle) (bits : NativeGoldPbsDigits.Bits) (repetitions : Usize)
    (evaluationRoots keyRoots : Vector Digest) (runtime : Runtime) (built : Built)
    (computed : construct (input bundle bits repetitions evaluationRoots keyRoots) runtime = some built) :
    ∀ source ∈ built.context.sources.val, source.parameters = (entry bundle 0).initialized.parameters := by
  have spec := NativeGoldPbsHadamardContext.construct_spec _ runtime built computed
  obtain ⟨_,sources⟩ := NativeGoldPbsHadamardSources.build_spec _ _ _ _ _ _ spec.2.2.2.1
  intro source member
  rw [sources] at member
  obtain ⟨slot,atSlot⟩ := List.mem_ofFn.mp member
  subst source
  dsimp only
  split <;> rfl

def references (sources : Vector (Oracle Stored)) : Vector NativeGoldParameterStore.Reference :=
  ⟨sources.val.map (fun source => ⟨0,source.root⟩),by simpa only [List.length_map] using sources.property⟩

private theorem collect_source_role (bundle : Bundle) (sources : List (Oracle Stored))
    (retained : ∀ source ∈ sources, source.parameters = (entry bundle 0).initialized.parameters) :
    NativeGoldParameterStore.collect bundle.entries (sources.map (fun source => ⟨0,source.root⟩)) = some sources := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
      have later := ih (fun item member => retained item (List.mem_cons_of_mem source member))
      have head := retained source List.mem_cons_self
      have found : bundle.entries[0]? = some (entry bundle 0) := (ClassicalGoldRoleBundle.entry_spec bundle 0).1
      simp only [List.map_cons,NativeGoldParameterStore.collect,found,
        later,Option.map_some]
      congr 2
      cases source
      cases head
      rfl

theorem collected (bundle : Bundle) (bits : NativeGoldPbsDigits.Bits) (repetitions : Usize)
    (evaluationRoots keyRoots : Vector Digest) (runtime : Runtime) (built : Built)
    (computed : construct (input bundle bits repetitions evaluationRoots keyRoots) runtime = some built) :
    NativeGoldParameterStore.registry bundle.entries (references built.context.sources) = some built.context.sources := by
  have actual := collect_source_role bundle built.context.sources.val
    (retained_sources bundle bits repetitions evaluationRoots keyRoots runtime built computed)
  change NativeGoldParameterStore.collect bundle.entries (references built.context.sources).val =
    some built.context.sources.val at actual
  unfold NativeGoldParameterStore.registry
  split
  · rename_i missing
    rw [missing] at actual
    cases actual
  · rename_i output found
    have same : output = built.context.sources.val := Option.some.inj (found.symm.trans actual)
    subst output
    rfl

theorem digits_eight (bundle : Bundle) (repetitions : Usize) (evaluationRoots keyRoots : Vector Digest)
    (runtime : Runtime) (built : Built)
    (computed : construct (input bundle 8 repetitions evaluationRoots keyRoots) runtime = some built) :
    built.digits.val = 8 := by
  have spec := NativeGoldPbsHadamardContext.construct_spec _ runtime built computed
  obtain ⟨_,digits,_,_⟩ := NativeGoldPbsDigits.count_spec _ _ _ _ spec.1
  apply digits.trans
  change NativeGoldPbsDigits.loop 256 (by decide) (NativeFields.goldilocksModulus-1) = 8
  decide +kernel

theorem initialized {Memory : Type} (bundle : Bundle) (repetitions : Usize)
    (evaluationRoots keyRoots : Vector Digest) (runtime : Runtime) (built : Built)
    (computed : construct (input bundle 8 repetitions evaluationRoots keyRoots) runtime = some built)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : InputIndexedOracle.World)
    (prepared : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (query : NativeGoldPcsWire.Query)
    (parent : NativeTranscript.Transcript) (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (OracleProgram.run (NativeGoldRelationVerification.program built.context choose memory) world).run.1 =
      .verification prepared machine claim query parent (.done progress)) :
    built.context.shape.numVariables.val = 19 ∧ built.context.shape.width.val = 4 ∧
      built.context.shape.numFactors.val = 33 ∧ progress.receipts.length = 33 ∧
      NativeGoldParameterStore.registry bundle.entries (references built.context.sources) = some built.context.sources := by
  have dims := geometry bundle 8 repetitions evaluationRoots keyRoots runtime built computed
  have digits := digits_eight bundle repetitions evaluationRoots keyRoots runtime built computed
  have counts := NativeGoldPbsHadamardContext.counts _ runtime built computed
  have accepted := NativeGoldPbsHadamardContext.initialized _ runtime built computed choose memory world prepared machine claim query parent progress executed
  exact ⟨dims.1,dims.2,by omega,by omega,collected bundle 8 repetitions evaluationRoots keyRoots runtime built computed⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext
