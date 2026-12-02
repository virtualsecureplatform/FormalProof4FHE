module
public import FormalProof4FHE.HasteBoots.FirstReadMissKernel
public import FormalProof4FHE.HasteBoots.CompletedFirstReadKernel
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant
public import FormalProof4FHE.HasteBoots.PackedZeroMixing
@[expose] public section

/-! Native law of a base-field vector stream at its first positive read, on the
receipt-completed fibre of the prefix. Any event of the eventually collected
coefficient vector has at most its uniform probability. Two uniform bounds
are supplied: all lanes are roots of one fixed nonzero polynomial, and all
lanes of a flat first-reduction draw (row-major mixing matrix followed by the
point challenges) hide one fixed nonzero polynomial family.

Claimed: these three statements for a fixed event. Not claimed: that any
protocol quantity is fixed on the fibre. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldVectorEventLaw
open InputIndexedOracle (Input World law)
open OracleProgram (Program runPrefix)
open NativeFields (Goldilocks goldilocksModulus)
open CompletedFirstReadKernel (completed)
open FirstReadMissKernel (phase)
open MeasureTheory ProbabilityTheory OracleSpec OracleComp
noncomputable section

/-- The collector on `input` eventually returns a vector in `event`. -/
def Collected (count : ℕ) (event : (Fin count → Goldilocks) → Prop) (input : Input) (world : World) : Prop :=
  ∃ budget, (NativeFieldVectorLaw.values goldilocksModulus budget count (phase input) world).elim False event

/-- Any collector phase on the same input with an empty cursor gives the same event. -/
theorem collected_of_phase (count : ℕ) (event : (Fin count → Goldilocks) → Prop) (actual : NativeTranscript.FieldPhase)
    (world : World) (cursor : actual.consumed.length = 0)
    (occurred : ∃ budget, (NativeFieldVectorLaw.values goldilocksModulus budget count actual world).elim False event) :
    Collected count event actual.pending.input world := by
  obtain ⟨budget,occurred⟩ := occurred
  refine ⟨budget,?_⟩
  rw [← EqualityCollectorInputCongruence.coefficients goldilocksModulus budget count actual (phase actual.pending.input) world rfl cursor]
  exact occurred

/-- On the receipt-completed fibre of the first positive read of a framed
stream input, a hazard that entails a fixed vector event has at most the
uniform probability of that event. -/
theorem conditional {A : Type} (program : Program A) (world : World) (input : Input)
    (first : ProgramFirstStreamRead.First program world input)
    (frames : List TranscriptFrame.Frame) (encoded : input = TranscriptFrame.encodeMany frames)
    (count : ℕ) (event : (Fin count → Goldilocks) → Prop) (hazard : World → Prop)
    (entails : ∀ other, (completed program first.position other).run = (completed program first.position world).run →
      hazard other → Collected count event input other) :
    (law[|{other | (completed program first.position other).run = (completed program first.position world).run}])
      {other | hazard other} ≤ Pr{let value ← $ᵗ (Fin count → Goldilocks)}[event value] := by
  have replay : ObservationReplay.Replayable (completed program first.position) :=
    ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay first.position program)
  have unseen := ReceiptCandidateCompletion.framed_unseen_extended
    (fun candidate => runPrefix first.position program candidate) world frames (encoded ▸ first.fresh)
  rw [← encoded] at unseen
  have fresh : FreshShakeTail.Fresh (NativeShakeKernel.observed (completed program first.position world).run.2 world)
      (phase input).pending.input (phase input).consumed.length := by
    apply FreshShakeTail.observed_fresh
    intro position _
    exact CausalStreamExposure.unseen_coordinates _ _ unseen position
  let state := { CheckpointExecution.empty (Input := Input) (Digest := NativeRootMessage.Digest) NativeMerkleShapeFamily.shape with
    hash := JointHashCache.project (completed program first.position world).run.2 }
  have sampled := NativeFieldVectorLaw.eventual_le_uniform replay world NativeGoldColumnAuthentication.encoding (fun _ => 0)
    NativeMerkleShapeFamily.shape state rfl goldilocksModulus (by decide +kernel) count (phase input) fresh event
  exact (FactorPosteriorMismatch.conditional_mono replay world hazard (Collected count event input) entails).trans sampled

/-- Independent lanes are all roots of a fixed nonzero polynomial with at most
the `width`-th power of `degree/q`. -/
theorem roots_bound (width degree : ℕ) (difference : Polynomial Goldilocks) (nonzero : difference ≠ 0)
    (bounded : difference.natDegree ≤ degree) :
    Pr{let values ← $ᵗ (Fin width → Goldilocks)}[∀ lane, difference.eval (values lane) = 0] ≤
      ((degree : ENNReal)/Fintype.card Goldilocks)^width := by
  rw [PackedZeroMixing.all_rows_probability (fun value : Goldilocks => difference.eval value = 0)]
  apply pow_le_pow_left₀ zero_le
  rw [SampleableType.prEvent_uniformSample]
  apply ENNReal.div_le_div_right
  have count := PackedSumcheckProbability.agreement_card difference 0 degree nonzero bounded (by simp)
  simp only [Polynomial.eval_zero] at count
  exact_mod_cast count

/-- Row-major regrouping of a flat first-reduction draw into one mixing row
and one point challenge per lane. -/
def rows (width : ℕ) : (Fin (width*width+width) → Goldilocks) ≃ (Fin width → ((Fin width → Goldilocks) × Goldilocks)) :=
  ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Goldilocks)).trans (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    ((Equiv.prodCongr ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Goldilocks)).trans (Equiv.curry _ _ _))
      (Equiv.refl _)).trans PackedZeroMixing.rowCoins)

theorem rows_matrix (width : ℕ) (values : Fin (width*width+width) → Goldilocks) (lane column : Fin width) :
    (rows width values lane).1 column =
      values ⟨lane.val*width+column.val,by
        have := NativeGoldMatrixMeaning.address_bound width lane column
        omega⟩ := by
  change values (finSumFinEquiv (Sum.inl (finProdFinEquiv (lane,column)))) = _
  apply congrArg values
  apply Fin.ext
  change column.val+width*lane.val = lane.val*width+column.val
  ac_rfl

theorem rows_point (width : ℕ) (values : Fin (width*width+width) → Goldilocks) (lane : Fin width) :
    (rows width values lane).2 = values ⟨width*width+lane.val,by have := lane.isLt; omega⟩ := by
  change values (finSumFinEquiv (Sum.inr lane)) = _
  apply congrArg values
  apply Fin.ext
  rfl

/-- A flat uniform first-reduction draw hides a fixed nonzero polynomial family
in every lane with at most the `width`-th power of `(degree+1)/q`. -/
theorem hiding_bound (width degree : ℕ) (difference : Fin width → Polynomial Goldilocks)
    (nonzero : ∃ point, difference point ≠ 0) (bounded : ∀ point, (difference point).natDegree ≤ degree) :
    Pr{let values ← $ᵗ (Fin (width*width+width) → Goldilocks)}[
      ∀ lane, PackedZeroMixing.RowHides difference (rows width values lane)] ≤
      (((degree+1 : ℕ) : ENNReal)/Fintype.card Goldilocks)^width := by
  rw [SampleableType.prEvent_uniformSample_equiv (rows width)
    (fun coins => ∀ lane, PackedZeroMixing.RowHides difference (coins lane))]
  exact PackedZeroMixing.rows_bound difference degree nonzero bounded

end
end FormalProof4FHE.HasteBoots.NativeGoldVectorEventLaw
