module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalContextAtFirst
@[expose] public section

/-! All original registry slots are interpreted at the same actual first-read
cut. A cached candidate parameter record agrees with the original record,
or produces the existing shared full-history hash-collision event. -/
namespace FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut
open NativePrefixCodec (Vector)
open NativeSharedLookupParent (Oracle)
open NativeGoldBlockCode (Stored)
open NativeCanonicalLookupWire (Source)
open InputIndexedOracle (Input World)
open OracleProgram (Program run runPrefix)
noncomputable section

def AtCut {A : Type} {program : Program A} {world : World} {input : Input}
    (first : ProgramFirstStreamRead.First program world input) (key : Source)
    (parameters : NativeBrakedownContext.Parameters Stored) : Prop :=
  (key,SourceHistoryOwnerLog.selected (runPrefix first.position program world).run.2 key.1 key.2) ∈
    ProgramSourceReadCut.entries program first.position world ∧
  SourceHistoryOwnerLog.selected (run program world).run.2 key.1 key.2 =
    SourceHistoryOwnerLog.selected (runPrefix first.position program world).run.2 key.1 key.2 ∧
  (JointHashCache.project (runPrefix first.position program world).run.2).cache (GoldContextInput.bytes parameters) = some key.1

theorem at_cut {A : Type} {program : Program A} {world : World} {input : Input}
    (first : ProgramFirstStreamRead.First program world input) (key : Source)
    (parameters : NativeBrakedownContext.Parameters Stored)
    (cached : NativeLookupContextAtFirst.CachedAtFirst program world input key parameters) :
    AtCut first key parameters := by
  obtain ⟨original,selected,owner,known⟩ := cached
  have same := original.position_unique first
  exact ⟨same ▸ selected,same ▸ owner,same ▸ known⟩

def RegistryAtCut {A : Type} (program : Program A) (world : World) (registry : Vector (Oracle Stored))
    (result : NativeSharedLookupBody.Bound) : Prop :=
  ∃ sources : Vector Source,
    (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row registry.val) world).run.1 = some sources.val ∧
    ∀ entry ∈ result.machine.completed,
      ∀ first : ProgramFirstStreamRead.First program world entry.coefficients.phase.pending.input,
        ∀ slot : Fin registry.val.length, ∃ key,
          sources.val[slot.val]? = some key ∧ key.2 = (registry.val.get slot).root ∧
          (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (registry.val.get slot).parameters) world).run.1 = some key.1 ∧
          AtCut first key (registry.val.get slot).parameters

theorem registry {A : Type} {program : Program A} {world : World} {registry : Vector (Oracle Stored)}
    {result : NativeSharedLookupBody.Bound}
    (cached : NativeLookupContextAtFirst.RegistryCached program world registry result) :
    RegistryAtCut program world registry result := by
  obtain ⟨sources,computed,slots⟩ := cached
  refine ⟨sources,computed,?_⟩
  intro entry member first slot
  obtain ⟨key,keyAt,root,context,cuts⟩ := slots slot
  exact ⟨key,keyAt,root,context,at_cut first key _ (cuts entry member)⟩

/-- The analysis decoder uses the exact immutable owner already selected at
this cut, for every radius. No committed table is extracted or supplied. -/
theorem table_at_cut {A : Type} {program : Program A} {world : World} {input : Input}
    (first : ProgramFirstStreamRead.First program world input) (key : Source)
    (parameters : NativeBrakedownContext.Parameters Stored) (selected : AtCut first key parameters)
    (primitive : GoldCommonSourceTable.Primitive parameters) (capacity : GoldCommonSourceTable.Capacity parameters)
    (geometry : GoldHistorySourceTable.Geometry parameters) (dummy : NativeRootMessage.Digest) (radius : ℕ) :
    GoldHistorySourceTable.table parameters primitive capacity dummy key.1 key.2 (run program world).run.2 radius geometry =
      GoldHistorySourceTable.table parameters primitive capacity dummy key.1 key.2
        (runPrefix first.position program world).run.2 radius geometry := by
  unfold GoldHistorySourceTable.table
  rw [selected.2.1]

theorem parameters_unique {A : Type} {program : Program A} {world : World} {input : Input}
    (first : ProgramFirstStreamRead.First program world input) (key : Source)
    (original candidate : NativeBrakedownContext.Parameters Stored)
    (selected : AtCut first key original)
    (candidateCached : (JointHashCache.project (runPrefix first.position program world).run.2).cache
      (GoldContextInput.bytes candidate) = some key.1) (dummy : NativeRootMessage.Digest) :
    original = candidate ∨ NativeRootFamilyLifetime.Bad dummy (run program world).run.2 := by
  by_cases same : original = candidate
  · exact Or.inl same
  right
  have growing : (runPrefix first.position program world).run.2.IsPrefix (run program world).run.2 := by
    rw [first.history]
    exact List.take_prefix _ _
  have persistent := NativeRootFamilyAudit.cache_mono world _ _ ((OracleProgram.run_replay program).truthful world) growing
  apply Or.inr
  rw [NativeGoldBatchFamilyAvailability.reconstructed_hash]
  exact ⟨GoldContextInput.bytes original,GoldContextInput.bytes candidate,key.1,key.1,
    (fun equal => same (GoldContextInput.bytes_injective equal)),persistent selected.2.2,
    persistent candidateCached,HEq.rfl⟩

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (work : NativeGoldKeySwitchExtraction.Work)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (ctx.repetitions.val ≤ 2^14 ∧ ctx.switchingRepetitions.val ≤ 2^14) →
      (((∀ receipt ∈ prior.prior.radix.receipts, RegistryAtCut (ConstructedGoldClassicalStandardEntry.program ctx memory) world
          receipt.reached.assembly.registry receipt.completed.prepared.body) ∧
        RegistryAtCut (ConstructedGoldClassicalStandardEntry.program ctx memory) world
          reached.radix.assembly.registry reached.completed.prepared.body) ∨
      NativeLookupContextAtFirst.Bad (ConstructedGoldClassicalStandardEntry.program ctx memory) world) := by
  intro budget
  rcases ConstructedGoldClassicalContextAtFirst.initialized_standard ctx memory world prior reached work progress computed budget with cached | bad
  · exact Or.inl ⟨fun receipt member => registry (cached.1 receipt member),registry cached.2⟩
  · exact Or.inr bad

end
end FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut
