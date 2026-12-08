module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalBlindProducts
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindLookupCaller
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindLookupWork
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open ConstructedGoldPbsBlindLinearKernel (Hazard)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (run)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

def blindLinearFailure (dummy : Digest) (e : Tape × World) : Prop :=
  ¬extractionFailure ctx key decode a dummy e ∧
    ∃ n pos, Hazard (prefixProgram ctx.bundle (setup ctx key decode) a e.1 n) ctx.bundle M dummy pos e.2

theorem blind_linear_estimate (dummy : Digest) :
    RelationEstimate ctx key decode a dummy (fun p w => ∃ pos, Hazard p ctx.bundle M dummy pos w) (1/(2 : ENNReal)^240) := by
  constructor
  · rintro e n clean ⟨pos,h⟩
    have safe : ¬GlobalReferenceBad.OtherBad (prefixProgram ctx.bundle (setup ctx key decode) a e.1 (n+1)) e.2 :=
      fun h => clean ⟨n+1,Or.inr (Or.inr (Or.inr h))⟩
    exact ⟨pos,ConstructedGoldPbsBlindLinearKernel.hazard_continued _ h (fun h => safe (Or.inr (Or.inr (Or.inl h))))
      (fun h => safe (Or.inr (Or.inr (Or.inr h)))) (fun h => safe (Or.inr (Or.inl h)))⟩
  · intro A p
    exact ((CompletedFirstReadKernel.bound p _ _ (ConstructedGoldPbsBlindLinearKernel.conditional p ctx.bundle M dummy)).trans
      (selected_bytes_bound p _)).trans (mul_le_mul' ConstructedGoldPbsBlindLinearKernel.rate_bound le_rfl)

theorem external_blind_linear_risk (coins : Measure Tape) (dummy : Digest) :
    let μ := coins.prod law
    μ {e | blindLinearFailure ctx key decode a dummy e} ≤
      (1/(2 : ENNReal)^240) * ∫⁻ e, externalOracleWork ctx key decode a e ∂μ := by
  exact (blind_linear_estimate ctx key decode a dummy).lifetime ctx key decode a coins

theorem blind_digit_covered (dummy : Digest) (e : Tape × World) (failed : firstBlindDigits ctx key decode a dummy e) :
    blindLinearFailure ctx key decode a dummy e := by
  classical
  obtain ⟨opened,extract,lookup,n,first,c,mem,decoded,prior,reached,work,progress,verified,fault⟩ := failed
  let pre := setup ctx key decode
  let outer := prefixProgram ctx.bundle pre a e.1 (n+1)
  obtain ⟨called,c',mem',dec',pass,_⟩ := first.1
  have same : c = c' := congrArg (fun p : Context M × M => p.1) (Option.some.inj (decoded.symm.trans dec'))
  rw [←same] at pass
  have observed := submitted_observed ctx.bundle pre a e n c mem called decoded
  obtain ⟨r,member,linear | badLookup⟩ := ConstructedGoldPbsBlindRadixLookup.cases c mem e.2 prior reached work progress verified dummy _ fault
  · obtain ⟨layout,common,⟨factor,wrong⟩ | stop⟩ := ConstructedGoldPbsBlindRadixExecution.reduction c mem e.2 prior reached work progress verified
      outer observed dummy r member linear
    · exact (opened (blind_single_covered ctx key decode a dummy e (n+1) pass.1
        (ConstructedGoldPbsBlindRadixOpening.witness c mem e.2 prior reached work progress verified outer observed dummy r member layout common factor wrong))).elim
    · rcases ConstructedGoldPbsBlindLookupWork.stopped c mem e.2 prior reached work progress verified outer observed dummy r member ⟨layout,common,stop⟩ with
        ⟨pos,hit⟩ | other
      · rw [pass.1] at hit
        exact ⟨extract,n+1,pos,hit⟩
      · exact (extract ⟨n+1,Or.inr (Or.inr (Or.inr other))⟩).elim
  · have reps : c.repetitions.val ≤ 2^14 := by rw [pass.2.1]; decide
    have domain := ConstructedGoldPbsBlindLookupCaller.domain c mem e.2 prior reached work progress verified r member reps
    obtain ⟨roots,caller,i,bad⟩ := ConstructedGoldPbsBlindLookupCaller.rebuilt c mem e.2 prior reached work progress verified r member outer observed domain dummy badLookup
    have orig := (caller.toCaller.job i).original
    rw [NativeSharedLookupParent.models_list] at orig
    have checked := (ConstructedGoldPbsBlindRadixExecution.receipt c mem e.2 prior reached _ verified r member).1
    have child := NativeGoldRadixProgram.program_origin (ConstructedGoldPbsBlindLookupCaller.native c r) c.single c.batch r.memory e.2 r.reached r.lookup checked
    obtain ⟨rows,cols,len⟩ := radix_job_shape r.call.input.config _ child.2.2.2.2.1 _ orig
    have layout := ConstructedGoldPbsBlindRadixRoots.layout c mem e.2 prior reached _ verified r member
    rw [layout.2.1] at rows
    rcases external_lookup_job ctx key decode a pass.1 dummy e (n+1) caller i (by
      dsimp only
      rw [rows,cols,len,layout.2.2.1]
      decide) extract bad with h | h
    · exact (opened h).elim
    · exact (lookup h).elim

/-- Every remaining relation fault is priced once on the external interaction. -/
theorem remaining_blind_risk (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1))) :
    let μ := coins.prod law
    μ {e | firstBlindRelation ctx key decode a remainingBlindProducts dummy e} ≤
      (1/(2 : ENNReal)^230) * ∫⁻ e, externalOracleWork ctx key decode a e ∂μ := by
  intro μ
  let mono := ConstructedGoldPbsMonomialWork.candidates ctx.bundle dummy
  let prod := ConstructedGoldPbsBlindProductWork.candidates ctx.bundle dummy
  let L := {e | linkageFailure ctx key decode a dummy e}
  let P := {e | productCheckFailure ctx key decode a mono dummy e}
  let Q := {e | productCheckFailure ctx key decode a prod dummy e}
  let D := {e | blindLinearFailure ctx key decode a dummy e}
  have cover : {e | firstBlindRelation ctx key decode a remainingBlindProducts dummy e} ⊆ L ∪ (P ∪ (Q ∪ D)) := by
    intro e h
    rcases linkage_cases ctx key decode a dummy e h with link | rest
    · exact Or.inl link
    rcases blind_product_cases ctx key decode a dummy e primitive rest with mon | pro | digits
    · exact Or.inr (Or.inl mon)
    · exact Or.inr (Or.inr (Or.inl pro))
    · exact Or.inr (Or.inr (Or.inr (blind_digit_covered ctx key decode a dummy e digits)))
  have p := external_product_check_risk ctx key decode a coins dummy mono (NativeGoldMonomialCandidates.size ctx.bundle dummy)
  have q := external_product_check_risk ctx key decode a coins dummy prod (NativeGoldRelationCandidates.keyed_size _)
  have last := (measure_union_le (μ := μ) Q D).trans (add_le_add q (external_blind_linear_risk ctx key decode a coins dummy))
  have prods := (measure_union_le P _).trans (add_le_add p last)
  apply (((measure_mono cover).trans (measure_union_le L _)).trans
    (add_le_add (external_linkage_risk ctx key decode a coins dummy) prods)).trans
  rw [←add_mul,←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_one,ENNReal.toReal_ofNat]
  norm_num

/-- Lifetime false acceptance in terms of attacker work, observed oracle volume
and opening-read excess. There is no remaining unpriced verifier relation. -/
theorem adaptive_external_risk (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1))) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle pre a μ +
      (1/(2 : ENNReal)^157) * (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) +
      openingRate * (∑' n, ∫⁻ e, openingExcess ctx key decode a n e ∂μ) := by
  intro pre μ
  let V := ∫⁻ e, externalOracleWork ctx key decode a e ∂μ
  have count : (∫⁻ e, observationCount ctx key decode a e ∂μ) ≤ V := by
    apply lintegral_mono
    intro e
    apply iSup_mono
    intro n
    exact Nat.cast_le.mpr (Nat.le_add_right _ _)
  have priced := (external_blind_product_risk ctx key decode a coins dummy primitive).trans
    (add_le_add (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl count)) le_rfl) le_rfl)
      (remaining_blind_risk ctx key decode a coins dummy primitive))
  apply priced.trans
  rw [add_right_comm _ _ (1/2^230*V),add_assoc _ _ (1/2^230*V),add_assoc _ (1/2^255*V),←add_mul,←add_mul]
  apply add_le_add_left
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_one,ENNReal.toReal_ofNat]
  norm_num

/-- Volume and unfunded opening reads can share one measured allowance. -/
theorem adaptive_external_work_of_budget (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1))) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    let W := expectedServiceWork ctx.bundle pre a μ
    let V := ∫⁻ e, externalOracleWork ctx key decode a e ∂μ
    let X := ∑' n, ∫⁻ e, openingExcess ctx key decode a n e ∂μ
    V + 65537*X ≤ (15*2^25 : ENNReal)*W →
      (2 : ENNReal)^128 * μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤ W := by
  intro pre μ W V X budget
  have price : openingRate ≤ (1/(2 : ENNReal)^157)*65537 := by
    unfold openingRate
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
      ENNReal.toReal_pow,ENNReal.toReal_one,ENNReal.toReal_ofNat]
    norm_num
  have costs : 1/(2 : ENNReal)^157*V + openingRate*X ≤ 1/2^157*((15*2^25)*W) := by
    apply (add_le_add le_rfl (mul_le_mul' price le_rfl)).trans
    rw [mul_assoc,←mul_add]
    exact mul_le_mul' le_rfl budget
  have h : μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤ 1/2^132*W + 1/2^157*V + openingRate*X :=
    adaptive_external_risk ctx key decode a coins dummy primitive
  rw [add_assoc] at h
  apply (mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl costs)) (by positivity : 0 ≤ (2 : ENNReal)^128)).trans
  rw [←mul_assoc,←add_mul,←mul_assoc]
  conv_rhs => rw [←one_mul W]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_one,ENNReal.toReal_ofNat]
  norm_num

/-- A per-request read ceiling eliminates the excess term entirely. -/
theorem adaptive_external_work_128 (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)))
    (reads : verifierLengthBound ctx key decode 57) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    let W := expectedServiceWork ctx.bundle pre a μ
    (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) ≤ (15*2^25 : ENNReal)*W →
      (2 : ENNReal)^128 * μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤ W := by
  intro pre μ W volume
  apply adaptive_external_work_of_budget ctx key decode a coins dummy primitive
  simpa only [opening_excess_of_verifier_length ctx key decode a reads,lintegral_zero,tsum_zero,mul_zero,add_zero] using volume

/-- Checking setup and individual verifier invocations suffices for all adaptive callers. -/
theorem adaptive_external_work_of_local_costs (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)))
    (reads : verifierLengthBound ctx key decode 57)
    (bytes : verifierVolumeBound ctx key decode (15*2^25))
    (initial : ∀ w, observationWork (run (setup ctx key decode) w).run.2 ≤
      (15*2^25) * (PrivateCoinByteMachine.initialise a.code a.privateData).work) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    (2 : ENNReal)^128 * μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤ expectedServiceWork ctx.bundle pre a μ := by
  apply adaptive_external_work_128 ctx key decode a coins dummy primitive reads
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    expected_volume_of_local_costs ctx key decode a (coins.prod law) (15*2^25) (by decide) bytes initial

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
