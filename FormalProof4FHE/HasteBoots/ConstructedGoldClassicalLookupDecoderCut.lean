module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource
@[expose] public section

/-! Initialized lookup factors use the original allocated decoder and its
constructor-derived geometry, fixed at a common causal first-read history. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut
open NativePrefixCodec (Vector)
open NativeSharedLookupParent (Oracle)
open NativeGoldBlockCode (Stored)
open NativeCanonicalLookupWire (Source)
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open ConstructedGoldNativeScalarSource (Original scalar packed point)
open InputIndexedOracle (Input World)
open OracleProgram (Program run runPrefix)
noncomputable section

theorem scalar_at_cut {A : Type} {program : Program A} {world : World} {input : Input}
    (first : ProgramFirstStreamRead.First program world input) (bundle : Bundle) (stage : Stage)
    (original : Original stage) (key : Source)
    (selected : NativeLookupCommonFirstCut.AtCut first key (parameters bundle stage)) (dummy : NativeRootMessage.Digest) :
    scalar bundle stage original dummy key.1 key.2 (run program world).run.2 =
      scalar bundle stage original dummy key.1 key.2 (runPrefix first.position program world).run.2 := by
  unfold scalar packed ConstructedGoldNativeSource.logical
  rw [selected.2.1]

/-- The native raw point evaluates the same original factor fixed before its
first stream read, including the retained fourth coefficient lane. -/
theorem native_query_at_cut {A : Type} {program : Program A} {world : World} {input : Input}
    (first : ProgramFirstStreamRead.First program world input) (bundle : Bundle) (stage : Stage)
    (original : Original stage) (key : Source)
    (selected : NativeLookupCommonFirstCut.AtCut first key (parameters bundle stage)) (dummy : NativeRootMessage.Digest)
    (raw : List NativeGoldExtensionArithmetic.Word)
    (checked : NativeScalarQueryShape.check (parameters bundle stage).numVariables.val 4 raw.length = true) :
    ((NativeGoldScalarQuery.scalarQuery (parameters bundle stage).numVariables.val 4 raw).bind
      (NativeGoldCoefficientsQuery.interpret 4 (parameters bundle stage).numVariables.val)).map
        (fun query => query.evaluate (packed bundle stage original dummy key.1 key.2 (run program world).run.2)) =
      some (PaddedExtension.encode (padding := 1) NativeExtensionFields.goldilocksBasis
        (ExtensionQuery.evaluate _ (point _ raw checked)
          (scalar bundle stage original dummy key.1 key.2 (runPrefix first.position program world).run.2))) := by
  rw [ConstructedGoldNativeScalarSource.native_query bundle stage original dummy key.1 key.2 _ raw checked,
    scalar_at_cut first bundle stage original key selected dummy]

def RegistryDecoderCut {A : Type} (program : Program A) (world : World) (registry : Vector (Oracle Stored))
    (result : NativeSharedLookupBody.Bound) (bundle : Bundle) (stage : Stage) (original : Original stage) : Prop :=
  ∃ sources : Vector Source,
    (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row registry.val) world).run.1 = some sources.val ∧
    ∀ entry ∈ result.machine.completed,
      ∀ first : ProgramFirstStreamRead.First program world entry.coefficients.phase.pending.input,
        ∀ slot : Fin registry.val.length, ∃ key,
          sources.val[slot.val]? = some key ∧ key.2 = (registry.val.get slot).root ∧
          (registry.val.get slot).parameters = parameters bundle stage ∧
          (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (parameters bundle stage)) world).run.1 = some key.1 ∧
          NativeLookupCommonFirstCut.AtCut first key (parameters bundle stage) ∧
          ∀ dummy, scalar bundle stage original dummy key.1 key.2 (run program world).run.2 =
            scalar bundle stage original dummy key.1 key.2 (runPrefix first.position program world).run.2

theorem upgrade {A : Type} {program : Program A} {world : World} {registry : Vector (Oracle Stored)}
    {result : NativeSharedLookupBody.Bound} (bundle : Bundle) (stage : Stage) (original : Original stage)
    (cuts : NativeLookupCommonFirstCut.RegistryAtCut program world registry result)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform registry (parameters bundle stage)) :
    RegistryDecoderCut program world registry result bundle stage original := by
  obtain ⟨sources,computed,slots⟩ := cuts
  refine ⟨sources,computed,?_⟩
  intro entry member first slot
  obtain ⟨key,keyAt,root,context,selected⟩ := slots entry member first slot
  have same := roles (registry.val.get slot) (List.get_mem _ _)
  rw [same] at context selected
  exact ⟨key,keyAt,root,same,context,selected,scalar_at_cut first bundle stage original key selected⟩

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (work : NativeGoldKeySwitchExtraction.Work)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (ctx.repetitions.val ≤ 2^14 ∧ ctx.switchingRepetitions.val ≤ 2^14) →
      (((∀ receipt ∈ prior.prior.radix.receipts, RegistryDecoderCut (ConstructedGoldClassicalStandardEntry.program ctx memory) world
          receipt.reached.assembly.registry receipt.completed.prepared.body ctx.bundle .coefficients (Or.inl rfl)) ∧
        RegistryDecoderCut (ConstructedGoldClassicalStandardEntry.program ctx memory) world
          reached.radix.assembly.registry reached.completed.prepared.body ctx.bundle .finalCoefficients (Or.inr rfl)) ∨
      NativeLookupContextAtFirst.Bad (ConstructedGoldClassicalStandardEntry.program ctx memory) world) := by
  intro budget
  have roles := ConstructedGoldClassicalLookupSourceRoles.initialized_standard ctx memory world prior reached work progress computed
  rcases NativeLookupCommonFirstCut.initialized_standard ctx memory world prior reached work progress computed budget with cuts | bad
  · exact Or.inl ⟨fun receipt member => upgrade ctx.bundle .coefficients (Or.inl rfl) (cuts.1 receipt member) (roles.1 receipt member),
      upgrade ctx.bundle .finalCoefficients (Or.inr rfl) cuts.2 roles.2⟩
  · exact Or.inr bad

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut
