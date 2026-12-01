module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEqualityExposure
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource
public import FormalProof4FHE.HasteBoots.ProgramSourceReadCut
public import FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources
public import FormalProof4FHE.HasteBoots.ContextAtResolvedRead
@[expose] public section

/-! Compute original-allocation source tables from the actual pre-read packet.
The factory uses the residual read, old parent metadata and earlier observations.
The context-filtered factory uses the cached original parameter hash. Actual
initialized endpoints derive the first-read witness and retain unresolved-source
and late-context branches; they receive no independent framing or source facts. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program)
open ConstructedGoldClassicalExtractionObligations (nativeContext)
open ConstructedGoldClassicalExtractionPrefixSource (Table parameters primitive capacity)
open ConstructedGoldClassicalExtractionSource (View)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work shape)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeRootMessage (Digest)
open NativeCanonicalLookupWire (Source)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (Program run runPrefix)
noncomputable section

def tables {Memory A : Type} (dummy : Digest) (ctx : Context Memory) (radius : ℕ)
    (packet : (Program A ⊕ A) × List Observation) : List (Source × Table ctx) :=
  (ProgramSourceReadCut.view packet).map (fun entry => (entry.1,
    GoldCommonSourceTable.rectangular (parameters ctx) (primitive ctx) (capacity ctx)
      dummy entry.1.1 entry.1.2 entry.2 radius))

local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- Retain only the context whose original parameter preimage is already cached. -/
def contextTables {Memory A : Type} (dummy : Digest) (ctx : Context Memory) (radius : ℕ)
    (packet : (Program A ⊕ A) × List Observation) : List (Source × Table ctx) :=
  match (JointHashCache.project packet.2).cache (GoldContextInput.bytes (parameters ctx)) with
  | none => []
  | some context => (tables dummy ctx radius packet).filter (fun entry => decide (entry.1.1 = context))

theorem replay {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (radius position : ℕ)
    (world other : World) (agrees : ObservationReplay.Agrees other (runPrefix position (program ctx memory) world).run.2) :
    tables dummy ctx radius (runPrefix position (program ctx memory) other).run =
      tables dummy ctx radius (runPrefix position (program ctx memory) world).run :=
  congrArg (tables dummy ctx radius) ((OracleProgram.prefix_replay position (program ctx memory)).replay world other agrees)

theorem event_measurable {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory)
    (radius position : ℕ) (event : List (Source × Table ctx) → Prop) :
    MeasurableSet {world | event (tables dummy ctx radius (runPrefix position (program ctx memory) world).run)} := by
  apply OracleProgramHistory.event_measurable (OracleProgram.prefix_replay position (program ctx memory))
    (fun packet _ => event (tables dummy ctx radius packet))
  intro packet
  by_cases yes : event (tables dummy ctx radius packet)
  · simp only [yes,Set.ofPred_true]
    exact MeasurableSet.univ
  · simp only [yes,Set.ofPred_false]
    exact MeasurableSet.empty

theorem resolved_table {Memory A : Type} (dummy : Digest) (ctx : Context Memory) (radius : ℕ)
    {program : Program A} {world : World} {input : InputIndexedOracle.Input}
    (first : ProgramFirstStreamRead.First program world input) (key : Source)
    (mentioned : key ∈ ProgramSourceReadCut.sourceKeys (runPrefix first.position program world).run.2 input) :
    (key,GoldCommonSourceTable.rectangular (parameters ctx) (primitive ctx) (capacity ctx) dummy key.1 key.2
      (SourceHistoryOwnerLog.selected (run program world).run.2 key.1 key.2) radius) ∈
        tables dummy ctx radius (runPrefix first.position program world).run := by
  have resolved := mentioned
  rw [ProgramSourceReadCut.sourceKeys_eq_native dummy] at resolved
  have same := ProgramSourceReadCut.resolved dummy first key resolved
  unfold tables
  change _ ∈ (ProgramSourceReadCut.entries program first.position world).map _
  rw [ProgramSourceReadCut.first_entries first]
  apply List.mem_map.mpr
  refine ⟨(key,SourceHistoryOwnerLog.selected (runPrefix first.position program world).run.2 key.1 key.2),?_,?_⟩
  · exact List.mem_map.mpr ⟨key,mentioned,rfl⟩
  · rw [same]

theorem context_replay {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (radius position : ℕ)
    (world other : World) (agrees : ObservationReplay.Agrees other (runPrefix position (program ctx memory) world).run.2) :
    contextTables dummy ctx radius (runPrefix position (program ctx memory) other).run =
      contextTables dummy ctx radius (runPrefix position (program ctx memory) world).run :=
  congrArg (contextTables dummy ctx radius) ((OracleProgram.prefix_replay position (program ctx memory)).replay world other agrees)

theorem context_event_measurable {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory)
    (radius position : ℕ) (event : List (Source × Table ctx) → Prop) :
    MeasurableSet {world | event (contextTables dummy ctx radius (runPrefix position (program ctx memory) world).run)} := by
  apply OracleProgramHistory.event_measurable (OracleProgram.prefix_replay position (program ctx memory))
    (fun packet _ => event (contextTables dummy ctx radius packet))
  intro packet
  by_cases yes : event (contextTables dummy ctx radius packet)
  · simp only [yes,Set.ofPred_true]
    exact MeasurableSet.univ
  · simp only [yes,Set.ofPred_false]
    exact MeasurableSet.empty

theorem first_table {Memory A : Type} (dummy : Digest) (ctx : Context Memory) (radius : ℕ)
    {program : Program A} {world : World} {input : InputIndexedOracle.Input}
    (first : ProgramFirstStreamRead.First program world input) (key : Source)
    (mentioned : key ∈ NativeParentLedger.direct input) :
    (key,GoldCommonSourceTable.rectangular (parameters ctx) (primitive ctx) (capacity ctx) dummy key.1 key.2
      (SourceHistoryOwnerLog.selected (run program world).run.2 key.1 key.2) radius) ∈
        tables dummy ctx radius (runPrefix first.position program world).run :=
  resolved_table dummy ctx radius first key ((ProgramSourceReadCut.direct_sourceKeys _ _).subset mentioned)

theorem initialized {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    let native := nativeContext ctx prior reached
    ∃ draw points, NativeGoldSingleEqualityData.Facts world native.parent (shape native) work.machine.inner draw points ∧
      ∃ first : ProgramFirstStreamRead.First (program ctx memory) world (fieldPhase draw.request).pending.input,
        ∀ (prepared : NativeGoldPcsWorkers.Prepared) (view : View dummy ctx memory world prior reached work prepared) (radius : ℕ),
          ¬NativeTranscriptFraming.Framed native.parent ∨
          (view.context,work.terminal.source.root) ∉ NativeParentLedger.direct native.parent.input ∨
          ((view.context,work.terminal.source.root),view.table radius) ∈
            tables dummy ctx radius (runPrefix first.position (program ctx memory) world).run := by
  classical
  obtain ⟨_,_,draw,points,facts,_,_,_,⟨first⟩,_⟩ :=
    ConstructedGoldClassicalExtractionEqualityExposure.initialized ctx memory world prior reached work progress computed
  refine ⟨draw,points,facts,first,?_⟩
  intro prepared view radius
  by_cases framed : NativeTranscriptFraming.Framed (nativeContext ctx prior reached).parent
  · by_cases mentioned : (view.context,work.terminal.source.root) ∈ NativeParentLedger.direct (nativeContext ctx prior reached).parent.input
    · right
      right
      have kept := NativeGoldSingleEqualitySources.parent_sources (nativeContext ctx prior reached).parent
        (shape (nativeContext ctx prior reached)) draw.request facts.header
        (NativeGoldSingleEqualitySources.product_shape_fits _) framed
      have source := first_table dummy ctx radius first (view.context,work.terminal.source.root) (kept.subset mentioned)
      rw [ConstructedGoldClassicalExtractionSource.selected_log dummy ctx memory world prior reached work view] at source
      rw [NativeGoldSingleSelectedTable.view_table view radius]
      exact source
    · exact Or.inr (Or.inl mentioned)
  · exact Or.inl framed

theorem initialized_context {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    let native := nativeContext ctx prior reached
    ∃ draw points, NativeGoldSingleEqualityData.Facts world native.parent (shape native) work.machine.inner draw points ∧
      ∃ first : ProgramFirstStreamRead.First (program ctx memory) world (fieldPhase draw.request).pending.input,
        ∀ (prepared : NativeGoldPcsWorkers.Prepared) (view : View dummy ctx memory world prior reached work prepared) (radius : ℕ),
          (view.context,work.terminal.source.root) ∉ ProgramSourceReadCut.sourceKeys
            (runPrefix first.position (program ctx memory) world).run.2 (fieldPhase draw.request).pending.input ∨
          ProgramContextTarget.Bad (program ctx memory) world ∨
          ((view.context,work.terminal.source.root),view.table radius) ∈
            contextTables dummy ctx radius (runPrefix first.position (program ctx memory) world).run := by
  classical
  obtain ⟨_,_,draw,points,facts,_,_,_,⟨first⟩,_⟩ :=
    ConstructedGoldClassicalExtractionEqualityExposure.initialized ctx memory world prior reached work progress computed
  refine ⟨draw,points,facts,first,?_⟩
  intro prepared view radius
  by_cases resolved : (view.context,work.terminal.source.root) ∈ ProgramSourceReadCut.sourceKeys
      (runPrefix first.position (program ctx memory) world).run.2 (fieldPhase draw.request).pending.input
  · right
    have full := ConstructedGoldClassicalExtractionPrefixSource.initialized_context_log ctx memory world prior reached work progress computed
    have hashed : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (parameters ctx)) world).run.1 = some view.context := view.hashed
    rcases ContextAtResolvedRead.cached_or_bad (program ctx memory) world _ first (parameters ctx)
        (view.context,work.terminal.source.root) hashed full resolved with cached | bad
    · right
      unfold contextTables
      rw [cached]
      apply List.mem_filter.mpr
      constructor
      · have source := resolved_table dummy ctx radius first (view.context,work.terminal.source.root) resolved
        rw [ConstructedGoldClassicalExtractionSource.selected_log dummy ctx memory world prior reached work view] at source
        rw [NativeGoldSingleSelectedTable.view_table view radius]
        exact source
      · exact decide_eq_true rfl
    · exact Or.inl bad
  · exact Or.inl resolved

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource
