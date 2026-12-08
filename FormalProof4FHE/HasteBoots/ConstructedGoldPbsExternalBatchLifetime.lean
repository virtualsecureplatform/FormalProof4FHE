module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalBatchWork
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalColumnCoins
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape Prefix)
open MeasureTheory ProbabilityTheory
noncomputable section

/-- With a fixed world each packet is realized by a finite restored tape.
The countable union below allows a world-dependent predicate for which only
the fixed-tape slices have been shown measurable. -/
theorem measurable_packet_slices {A : Type} (p : Tape → World → NativeTranscript.Execution A)
    (replay : ∀ t, ObservationReplay.Replayable (p t)) (finite : PrivateCoinMachine.FiniteResult p)
    (test : A × List NativeTranscript.Observation → World → Prop)
    (slices : ∀ t, MeasurableSet {w | test (p t w).run w}) :
    MeasurableSet {e : Tape × World | test (p e.1 e.2).run e.2} := by
  let restore := fun u : Prefix => PrivateCoinProgramPrefix.restore u.1 u.2
  let same := fun t => {e : Tape × World | (p e.1 e.2).run = (p t e.2).run}
  have measurableSame (t) : MeasurableSet (same t) := by
    let vals := Set.range (fun w => (p t w).run)
    have eqn : same t = ⋃ r ∈ vals, {e : Tape × World | (p e.1 e.2).run = r} ∩
        (Prod.snd ⁻¹' {w | (p t w).run = r}) := by
      ext e
      simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨_,⟨e.2,rfl⟩,h,rfl⟩,fun ⟨_,_,h,k⟩ => h.trans k.symm⟩
    rw [eqn]
    apply MeasurableSet.biUnion (OracleExecutionLaw.range_countable (replay t))
    exact fun r _ => (PrivateCoinScores.event_measurable replay finite (· = r)).inter
      ((OracleExecutionLaw.event_measurable (replay t) (· = r)).preimage measurable_snd)
  have eqn : {e : Tape × World | test (p e.1 e.2).run e.2} =
      ⋃ u : Prefix, same (restore u) ∩ (Prod.snd ⁻¹' {w | test (p (restore u) w).run w}) := by
    ext e
    simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq]
    constructor
    · intro yes
      obtain ⟨k,fix⟩ := finite e.1 e.2
      let u : Prefix := ⟨k, fun i => e.1 i⟩
      have h := fix (restore u) (fun i => by simp [restore,u,PrivateCoinProgramPrefix.restore,i.isLt])
      exact ⟨u,h.symm,h.symm ▸ yes⟩
    · rintro ⟨u,h,yes⟩
      change (p e.1 e.2).run = _ at h
      rwa [h]
  rw [eqn]
  exact MeasurableSet.iUnion (fun u => (measurableSame _).inter ((slices (restore u)).preimage measurable_snd))

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

theorem batchAt_measurable (n fuel : ℕ) (role : Fin 4) (dummy : Digest) :
    MeasurableSet {e | batchAt ctx key decode a e n fuel role dummy} := by
  let pre := setup ctx key decode
  let p := fun t => primitivePrefix ctx.bundle pre a t n fuel
  let x := ClassicalGoldRoleBundle.target ctx.bundle role
  let r := NativeBrakedownCalibration.radius .goldilocks x.role
  let getId := fun d : Deployment M => fun i : Fin 64 => (d.publicData[i.val]?).getD 0
  let idAt := fun w => getId (OracleProgram.run pre w).run.1
  let step := @OracleProgramMachine.step PrivateCoinByteMachine.State
  let bad := fun id packet w => NativeGoldBatchFieldProximity.event dummy x.ctx x.primitive r id step packet w ∨
    NativeGoldBatchProfileColumnExposure.event dummy x.ctx x.primitive id step packet r w
  apply measurable_packet_slices p (fun t => primitive_replay ctx.bundle pre a t n fuel) (primitive_finite ctx.bundle pre a n fuel)
    (fun packet w => bad (idAt w) packet w)
  intro t
  have eqn : {w | bad (idAt w) (p t w).run w} =
      ⋃ id : Digest, {w | idAt w = id} ∩ {w | bad id (p t w).run w} := by ext; simp
  rw [eqn]
  apply MeasurableSet.iUnion
  intro id
  have hm := OracleExecutionLaw.event_measurable (OracleProgram.run_replay pre) (fun s => getId s.1 = id)
  have old := primitive_replay ctx.bundle pre a t n fuel
  exact hm.inter ((NativeGoldBatchFieldProximity.event_measurable dummy x.ctx x.primitive r id step old).union
    (NativeGoldBatchProfileColumnExposure.event_measurable old dummy x.ctx x.primitive id step r))

theorem gated_batch_product (coins : Measure Tape) (n k : ℕ) (role : Fin 4) (dummy : Digest)
    (gate : Set (Tape × World)) (hm : MeasurableSet gate)
    (fixed : ∀ t w other, (primitivePrefix ctx.bundle (setup ctx key decode) a t n k other).run =
      (primitivePrefix ctx.bundle (setup ctx key decode) a t n k w).run → ((t,other) ∈ gate ↔ (t,w) ∈ gate)) :
    (coins.prod law) (gate ∩ {e | batchAt ctx key decode a e n k role dummy}) ≤
      (1/(2 : ENNReal)^164 + 1/2^141) * (coins.prod law) gate := by
  rw [Measure.prod_apply (hm.inter (batchAt_measurable ctx key decode a n k role dummy)),Measure.prod_apply hm,
    ←lintegral_const_mul' _ _ (by finiteness)]
  exact lintegral_mono (fun t => gated_batch_probability ctx key decode a t n k role dummy (Prod.mk t ⁻¹' gate)
    (hm.preimage (measurable_const.prodMk measurable_id)) (fixed t))

/-- Probability of actual field or column failures at one named verifier
primitive depth and role per service tick, over unlimited adaptive calls. -/
theorem batch_sites_lifetime (coins : Measure Tape) (fuel : ℕ → ℕ) (role : ℕ → Fin 4) (dummy : Digest) :
    let pre := setup ctx key decode
    (coins.prod law) {e | ∃ n, e ∈ sent ctx.bundle pre a n ∧ batchAt ctx key decode a e n (fuel n) (role n) dummy} ≤
      (1/(2 : ENNReal)^164 + 1/2^141) * expectedServiceWork ctx.bundle pre a (coins.prod law) := by
  intro pre
  apply batch_lifetime_work ctx key decode a coins fuel role dummy _ _ (fun _ h => h)
  change MeasurableSet {e | ∃ n, e ∈ sent ctx.bundle pre a n ∧ batchAt ctx key decode a e n (fuel n) (role n) dummy}
  rw [show {e | ∃ n, e ∈ sent ctx.bundle pre a n ∧ batchAt ctx key decode a e n (fuel n) (role n) dummy} =
    ⋃ n, sent ctx.bundle pre a n ∩ {e | batchAt ctx key decode a e n (fuel n) (role n) dummy} by ext; simp]
  exact MeasurableSet.iUnion (fun n => (sent_measurable ctx.bundle pre a n).inter
    (batchAt_measurable ctx key decode a n (fuel n) (role n) dummy))

/-- Across 457 named batch sites per transmitted request, the combined
field and column failures cost at most 2^-132 per unit of expected work.
The selected depths and roles may vary with the tick and slot. -/
theorem batch_457_sites (coins : Measure Tape) (fuel : Fin 457 → ℕ → ℕ) (role : Fin 457 → ℕ → Fin 4) (dummy : Digest) :
    let pre := setup ctx key decode
    (coins.prod law) {e | ∃ (i : Fin 457) (n : ℕ), e ∈ sent ctx.bundle pre a n ∧
      batchAt ctx key decode a e n (fuel i n) (role i n) dummy} ≤
      (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle pre a (coins.prod law) := by
  intro pre
  let fails := fun (i : Fin 457) => {e | ∃ n, e ∈ sent ctx.bundle pre a n ∧
    batchAt ctx key decode a e n (fuel i n) (role i n) dummy}
  rw [show {e | ∃ (i : Fin 457) (n : ℕ), e ∈ sent ctx.bundle pre a n ∧
      batchAt ctx key decode a e n (fuel i n) (role i n) dummy} = ⋃ i, fails i by ext; simp [fails]]
  apply (measure_iUnion_fintype_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => batch_sites_lifetime ctx key decode a coins (fuel i) (role i) dummy)).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
