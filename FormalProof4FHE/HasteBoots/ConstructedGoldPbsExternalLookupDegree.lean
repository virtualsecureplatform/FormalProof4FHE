module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAlgebraicRates
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open InputIndexedOracle (World law)
open NativeRootMessage (Digest)
open OracleProgram (Program run runPrefix)
open MeasureTheory ProbabilityTheory
noncomputable section

/-- Compression and reciprocal tests retain the degree of the lookup job
that issued the first read. -/
def lookupCompressionAt {A : Type} (p : Program A) (pos D : ℕ) (dummy : Digest) (w : World) : Prop :=
  ∃ c : FirstCompressionCandidate.Candidate p pos w, RefinedCompressionKernel.complexity c.toCandidate ≤ D ∧
    LookupCompressionKernel.Event c.toCandidate dummy w

def lookupDegreeRate (D : ℕ) : ENNReal := (D : ENNReal)/(NativeFields.goldilocksModulus^3 : ℕ)

private def scoreDegree {A : Type} (D : ℕ) (packet : (Program A ⊕ A) × List NativeTranscript.Observation) : ENNReal :=
  (ScalarEquationWork.selectedBytes OracleProgramMachine.step packet : ENNReal) * lookupDegreeRate D

private theorem price_selected {A : Type} {p : Program A} {pos D : ℕ} {reference w : World}
    (c : LookupSourceCandidate.Candidate p pos reference)
    (same : (ParentFactorFiber.extend (runPrefix pos p) reference).run = (ParentFactorFiber.extend (runPrefix pos p) w).run) :
    lookupDegreeRate D ≤ scoreDegree D (runPrefix pos p w).run := by
  have selected := c.first.selected
  rw [c.first_position,ParentFactorFiber.old_packet (runPrefix pos p) w reference same] at selected
  simp only [scoreDegree,ScalarEquationWork.selectedBytes,selected]
  have sized : 1 ≤ c.draw.coefficients.phase.pending.input.length := (by decide : 1 ≤ 64).trans (LookupStreamWorkRate.key_length c)
  exact (one_mul _).symm.le.trans (mul_le_mul' (by exact_mod_cast sized) le_rfl)

private theorem compression_price {A : Type} (p : Program A) (pos D : ℕ) (dummy : Digest) (w : World) :
    let past := ParentFactorFiber.extend (runPrefix pos p)
    (law[|{other | (past other).run = (past w).run}])
      {other | lookupCompressionAt p pos D dummy other ∧ ¬GlobalReferenceBad.Bad p dummy other} ≤ scoreDegree D (runPrefix pos p w).run := by
  intro past
  let E := fun other => lookupCompressionAt p pos D dummy other ∧ ¬GlobalReferenceBad.Bad p dummy other
  let replay := ParentFactorFiber.replay (OracleProgram.prefix_replay pos p)
  by_cases attained : ∃ ref, (past ref).run = (past w).run ∧ E ref
  · obtain ⟨ref,same,⟨⟨c,small,_⟩,safe⟩⟩ := attained
    have included := FactorPosteriorMismatch.conditional_mono replay w E
      (fun other => LookupCompressionKernel.Event c.toCandidate dummy other) (by
        rintro other fiber ⟨⟨c',_,hit⟩,safe'⟩
        have good := GlobalReferenceBad.good p pos dummy other safe'
        have counter : ¬JobReferenceFixation.CounterBad p other := by
          rintro (r | k)
          · exact good.receipt r
          · exact good.context k
        have inputs := FirstCompressionWorkPosition.input_fixed p pos ref other c c' (fiber.trans same.symm)
        rw [LookupCompressionKernel.event_fixed p pos ref other c.toCandidate c'.toCandidate dummy inputs
          (FirstCompressionCandidate.ordinal_unique c c' inputs) (fiber.trans same.symm) (GlobalReferenceBad.good p pos dummy ref safe) counter]
        exact hit)
    have priced := RefinedCompressionKernel.bound_of_complexity p pos ref c.toCandidate dummy D small
    change (law[|{other | (past other).run = (past ref).run}]) _ ≤ _ at priced
    rw [same] at priced
    exact (included.trans priced).trans (price_selected c.toCandidate same)
  · have empty := FactorPosteriorMismatch.conditional_mono replay w E (fun _ => False)
      (fun other fiber hit => attained ⟨other,fiber,hit⟩)
    exact empty.trans (by simp)

private theorem reciprocal_price {A : Type} (p : Program A) (pos D : ℕ) (dummy : Digest) (w : World) :
    let past := ParentFactorFiber.extend (runPrefix pos p)
    (law[|{other | (past other).run = (past w).run}])
      {other | OffsetPositionKernel.BoundedEvent p pos D dummy other} ≤ scoreDegree D (runPrefix pos p w).run := by
  intro past
  let E := OffsetPositionKernel.BoundedEvent p pos D dummy
  let replay := ParentFactorFiber.replay (OracleProgram.prefix_replay pos p)
  by_cases attained : ∃ ref, (past ref).run = (past w).run ∧ E ref
  · obtain ⟨ref,same,inp,ordinal,cost,small,⟨⟨packet,_⟩,_⟩⟩ := attained
    exact (OffsetPositionKernel.conditional p pos D w dummy).trans (price_selected packet.val.source same)
  · have empty := FactorPosteriorMismatch.conditional_mono replay w E (fun _ => False)
      (fun other fiber hit => attained ⟨other,fiber,hit⟩)
    exact empty.trans (by simp)

def lookupDegreeCheck {A : Type} (p : Program A) (D : ℕ) (dummy : Digest) (w : World) : Prop :=
  ∃ pos, lookupCompressionAt p pos D dummy w ∨ OffsetPositionKernel.Event p pos D dummy w

theorem lookup_degree_continued {A B : Type} (p : Program A) (k : A → Program B) (D : ℕ) (dummy : Digest) (w : World)
    (h : lookupDegreeCheck p D dummy w) : lookupDegreeCheck (OracleProgram.bind p k) D dummy w := by
  obtain ⟨pos,h⟩ := h
  refine ⟨pos,?_⟩
  rcases h with ⟨c,small,hit⟩ | ⟨inp,ordinal,cost,small,hit⟩
  · exact Or.inl ⟨FirstCompressionContinuation.candidate c k,small,
      (CompressionContinuation.kernel c.toCandidate k dummy).symm ▸ hit⟩
  · exact Or.inr ⟨inp,ordinal,cost,small,OffsetContinuation.event k dummy hit⟩

theorem program_lookup_degree_risk {A : Type} (p : Program A) (D : ℕ) (dummy : Digest) :
    law {w | lookupDegreeCheck p D dummy w ∧ ¬GlobalReferenceBad.Bad p dummy w} ≤
      (lookupDegreeRate D + lookupDegreeRate D) * ∫⁻ w, (observationWork (run p w).run.2 : ENNReal) ∂law := by
  let score := fun pos w => scoreDegree D (runPrefix pos p w).run
  let charge := fun w => ScalarEquationWork.totalBytes p w * lookupDegreeRate D
  have sum (w) : ∑' pos, score pos w = charge w := by
    simp only [score,scoreDegree,charge,ScalarEquationWork.totalBytes,ENNReal.tsum_mul_right]
  have bound (family : ℕ → World → Prop) (per : ∀ pos, law {w | family pos w} ≤ ∫⁻ w, score pos w ∂law) :
      law {w | ∃ pos, family pos w} ≤ lookupDegreeRate D * ∫⁻ w, (observationWork (run p w).run.2 : ENNReal) ∂law := by
    rw [show {w | ∃ pos, family pos w} = ⋃ pos, {w | family pos w} by ext; simp]
    apply ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum per)).trans
    rw [←lintegral_tsum (fun pos => (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay pos p) (scoreDegree D)).aemeasurable)]
    exact (lintegral_congr sum).le.trans (selected_bytes_bound p _)
  let comp := fun pos w => lookupCompressionAt p pos D dummy w ∧ ¬GlobalReferenceBad.Bad p dummy w
  let recip := fun pos w => OffsetPositionKernel.BoundedEvent p pos D dummy w
  have c := bound comp (fun pos => OracleFiberOuterBound.score_bound (ParentFactorFiber.replay (OracleProgram.prefix_replay pos p))
    _ (fun packet => scoreDegree D packet.1.1.1.1) (compression_price p pos D dummy))
  have r := bound recip (fun pos => OracleFiberOuterBound.score_bound (ParentFactorFiber.replay (OracleProgram.prefix_replay pos p))
    _ (fun packet => scoreDegree D packet.1.1.1.1) (reciprocal_price p pos D dummy))
  have sub : {w | lookupDegreeCheck p D dummy w ∧ ¬GlobalReferenceBad.Bad p dummy w} ⊆
      {w | ∃ pos, comp pos w} ∪ {w | ∃ pos, recip pos w} := by
    rintro w ⟨⟨pos,h | h⟩,safe⟩
    · exact Or.inl ⟨pos,h,safe⟩
    · exact Or.inr ⟨pos,(OffsetPositionKernel.safe_iff p pos D dummy w).mpr ⟨h,safe⟩⟩
  rw [add_mul]
  exact ((measure_mono sub).trans (measure_union_le _ _)).trans (add_le_add c r)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
