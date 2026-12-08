module
public import FormalProof4FHE.HasteBoots.NativeRootExtensionMentions
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorChallengeBinding
public import FormalProof4FHE.HasteBoots.NativeGoldNttCompressionExposure
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindSplit
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOwnerCut
open NativeGoldAccumulatorChallengeBinding (At)
open NativeCanonicalLookupWire (Source)
open OracleProgram (run runPrefix)
open NativeGoldAccumulatorWire (Shape)
open NativeLookupRequestWire (Row)
open TranscriptFrame (encodeMany)
noncomputable section

theorem recognized {M : Type} {i : ℕ} (a : At M i) :
    NativeRootInputView.frameSources a.binding = some a.work.queries.bound.keys.val :=
  NativeRootInputView.accumulator_complete
    ((a.ctx.shape.polynomialSize,a.ctx.shape.rounds,a.ctx.shape.paddedRounds),
      a.ctx.initial,a.ctx.final,a.work.queries.bound.keys)

/-- The read cut applies to keys already present in the incoming transcript,
as well as keys that the binding frame contributes. -/
theorem mentioned {M : Type} {i : ℕ} (a : At M i) (key : Source)
    (present : key ∈ NativeParentLedger.direct a.ctx.parent.input ∨
      ∃ keys, NativeRootInputView.frameSources a.binding = some keys ∧ key ∈ keys) :
    key ∈ NativeParentLedger.direct a.entry.1.state.phase.pending.input := by
  obtain ⟨frames,bytes,valid⟩ := a.framed
  have whole := a.layout.1
  rw [bytes,← NativeGoldNttCompressionLayout.encodeMany_append] at whole
  rw [NativeParentLedger.direct,whole,NativeRootInputView.raw_complete _ (fun f h =>
    (List.mem_append.mp h).elim (valid f) (a.layout.2 f)),Option.getD_some]
  rcases present with parent | ⟨keys,parsed,inside⟩
  · rw [NativeParentLedger.direct,bytes,NativeRootInputView.raw_complete _ valid,Option.getD_some] at parent
    exact (NativeRootExtensionMentions.prefix_mentions frames a.frames).subset parent
  · exact NativeGoldNttCompressionExposure.mentions_member _ a.binding
      (List.mem_append_right _ List.mem_cons_self) keys parsed inside

theorem table_at_first {M A : Type} {i : ℕ} (a : At M i) (ambient : OracleProgram.Program A)
    (first : ProgramFirstStreamRead.First ambient a.world a.entry.1.state.phase.pending.input)
    (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest) (key : Source)
    (present : key ∈ NativeParentLedger.direct a.ctx.parent.input ∨
      ∃ keys, NativeRootInputView.frameSources a.binding = some keys ∧ key ∈ keys) :
    ConstructedGoldPbsBlindSplit.table bundle dummy (run ambient a.world).run.2 key 4 =
      ConstructedGoldPbsBlindSplit.table bundle dummy (runPrefix first.position ambient a.world).run.2 key 4 := by
  have frozen := ProgramSourceReadCut.resolved dummy first key (by
    rw [← ProgramSourceReadCut.sourceKeys_eq_native]
    exact (ProgramSourceReadCut.direct_sourceKeys _ _).subset (mentioned a key present))
  simp only [ConstructedGoldPbsBlindSplit.table,frozen]

/-- A snapshot already present before this read suffices at every endpoint
word size, even if the current frame supplies no direct mention. -/
theorem table_of_checkpoint {M A : Type} {i : ℕ} (a : At M i) (ambient : OracleProgram.Program A)
    (first : ProgramFirstStreamRead.First ambient a.world a.entry.1.state.phase.pending.input)
    (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest) (key : Source)
    (height : NativeMerkleShapeFamily.Height) (log : NativeRootFamilySourceSelection.Log)
    (present : ⟨(key.1,height),⟨key.2,log⟩⟩ ∈ (NativeGoldBatchFamilyAvailability.reconstructed dummy
      (runPrefix first.position ambient a.world).run.2).checkpoints.checkpoints) :
    ConstructedGoldPbsBlindSplit.table bundle dummy (run ambient a.world).run.2 key 4 =
      ConstructedGoldPbsBlindSplit.table bundle dummy (runPrefix first.position ambient a.world).run.2 key 4 := by
  have frozen := SourceHistoryOwnerLog.selected_append dummy _ ((run ambient a.world).run.2.drop first.position)
    key.1 key.2 height log present
  have split : (runPrefix first.position ambient a.world).run.2 ++ (run ambient a.world).run.2.drop first.position =
      (run ambient a.world).run.2 := by rw [first.history,List.take_append_drop]
  rw [split] at frozen
  simp only [ConstructedGoldPbsBlindSplit.table,frozen]

/-- Each bound Goldilocks source is frozen at the actual first read, for
every pair of native endpoint rows and every prior observation history. -/
theorem bound_table_at_first {M A : Type} {i : ℕ} (a : At M i) (ambient : OracleProgram.Program A)
    (first : ProgramFirstStreamRead.First ambient a.world a.entry.1.state.phase.pending.input)
    (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest) (key : Source)
    (bound : key ∈ a.work.queries.bound.keys.val) :
    ConstructedGoldPbsBlindSplit.table bundle dummy (run ambient a.world).run.2 key 4 =
      ConstructedGoldPbsBlindSplit.table bundle dummy (runPrefix first.position ambient a.world).run.2 key 4 :=
  table_at_first a ambient first bundle dummy key (Or.inr ⟨_,recognized a,bound⟩)

open NativeFields (Goldilocks)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldAccumulatorChallengeBinding (Reader conditional_roots)
open MeasureTheory ProbabilityTheory
open InputIndexedOracle (law)
open CompletedFirstReadKernel (completed)


/-- In the calibrated stage all seven keys use the coefficient-role context,
in exactly the source order used to construct the accumulator. -/
theorem bound_keys {M : Type} (ctx : ConstructedGoldClassicalAccumulatorEntry.Context M)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (built : ConstructedGoldClassicalAccumulatorEntry.Built)
    (constructed : ConstructedGoldClassicalAccumulatorEntry.build ctx prior = some built)
    (parent : NativeTranscript.Transcript) (world : InputIndexedOracle.World) (bound : NativeGoldAccumulatorWire.Bound)
    (success : (run (NativeGoldAccumulatorWire.binding parent built.shape built.initial built.final built.sources) world).run.1 =
      some bound) :
    bound.keys.val = built.sources.val.map (fun source =>
      (ConstructedGoldPbsBlindSplit.contextDigest ctx.radix.ntt.bundle world,source.root)) := by
  have geometry := ConstructedGoldClassicalAccumulatorEntry.build_parameters ctx prior built constructed
  have uniform (source) (member : source ∈ built.sources.val) :
      source.parameters = ClassicalGoldRoleBundle.parameters ctx.radix.ntt.bundle .coefficients := by
    have role := List.mem_map_of_mem (f := NativeSharedLookupParent.Oracle.parameters) member
    rw [geometry] at role
    simp only [List.mem_cons,List.not_mem_nil,or_false] at role
    rcases role with h | h | h | h | h | h | h <;> exact h
  have named := (NativeGoldAccumulatorWire.binding_origin _ _ _ _ _ world bound success).2.2.1
  have order := NativeRegistryAncestry.contexts_order NativeGoldBlockCode.description.row _ world _ named
  apply List.ext_getElem
  · simpa only [List.length_map] using order.length_eq.symm
  · intro j left right
    have inside : j < built.sources.val.length := by simpa only [List.length_map] using right
    have checked := (List.forall₂_iff_get.mp order).2 j inside left
    simp only [List.get_eq_getElem] at checked
    have actual := checked.1
    rw [uniform _ (List.getElem_mem inside)] at actual
    have fixed := congrArg Prod.fst (NativeGoldPbsParameters.context_exact
      (ClassicalGoldRoleBundle.parameters ctx.radix.ntt.bundle .coefficients) world)
    rw [List.getElem_map]
    apply Prod.ext
    · exact Option.some.inj (actual.symm.trans fixed)
    · exact checked.2
/-- Apply a round test to the ordered candidate tables of the binding. -/
def readTables (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest)
    (test : Shape → Row → Row → List (ℕ → Fin 4 → Goldilocks) → List Pair → Polynomial Goldilocks) : Reader :=
  fun shape initial final keys pairs history => test shape initial final
    (keys.val.map fun key => ConstructedGoldPbsBlindSplit.table bundle dummy history key 4) pairs

theorem difference_at_first {M A : Type} {i : ℕ} (a : At M i) (ambient : OracleProgram.Program A)
    (first : ProgramFirstStreamRead.First ambient a.world a.entry.1.state.phase.pending.input)
    (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest) (test : Shape → Row → Row → List (ℕ → Fin 4 → Goldilocks) → List Pair → Polynomial Goldilocks) :
    a.difference (readTables bundle dummy test) (run ambient a.world).run.2 =
      a.difference (readTables bundle dummy test) (runPrefix first.position ambient a.world).run.2 := by
  apply congrArg (fun tables => test a.ctx.shape a.ctx.initial a.ctx.final tables (a.previous.map Prod.snd))
  exact List.map_congr_left fun key bound => bound_table_at_first a ambient first bundle dummy key bound

/-- Charge the four-root event for a test on complete-history candidate
tables at the selected round's first read. -/
theorem conditional_table_roots {M N A : Type} {i : ℕ} (ambient : OracleProgram.Program A) (a : At M i)
    (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest) (test : Shape → Row → Row → List (ℕ → Fin 4 → Goldilocks) → List Pair → Polynomial Goldilocks)
    (history : (run (NativeGoldAccumulatorProgram.program a.ctx a.choose a.memory) a.world).run.2.Sublist (run ambient a.world).run.2)
    (first : ProgramFirstStreamRead.First ambient a.world a.entry.1.state.phase.pending.input)
    (safe : ¬ProgramReceiptCoverage.Bad ambient a.world) (collisionSafe : ¬ProgramReceiptCollision.Bad ambient a.world) :
    let read := readTables bundle dummy test
    let poly := a.difference read (run ambient a.world).run.2
    poly ≠ 0 → poly.natDegree ≤ 7 →
    (law[|{w | (completed ambient first.position w).run = (completed ambient first.position a.world).run}])
      {w | ∃ b : At N i, b.world = w ∧
        (run (NativeGoldAccumulatorProgram.program b.ctx b.choose b.memory) b.world).run.2.Sublist (run ambient b.world).run.2 ∧
        a.entry.1.state.phase.pending.input = b.entry.1.state.phase.pending.input ∧
        ¬ProgramReceiptCoverage.Bad ambient b.world ∧
        ∃ access : ProgramFirstStreamRead.First ambient b.world b.entry.1.state.phase.pending.input,
          access.position = first.position ∧ ∀ lane : Fin 4, (b.difference read (run ambient w).run.2).eval
            (b.entry.1.state.values[lane.val]?.getD 0 : Goldilocks) = 0} ≤
      ((7 : ENNReal) / Fintype.card Goldilocks)^4 := by
  dsimp only
  intro nonzero degree
  rw [difference_at_first a ambient first bundle dummy test] at nonzero degree
  apply le_trans (measure_mono ?_) (conditional_roots (N := N) ambient a _ history first safe collisionSafe nonzero degree)
  rintro w ⟨b,rfl,observed,same,otherSafe,access,position,roots⟩
  rw [difference_at_first b ambient access bundle dummy test,position] at roots
  exact ⟨b,rfl,observed,same,otherSafe,roots⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOwnerCut
