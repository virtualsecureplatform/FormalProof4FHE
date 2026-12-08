module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSingleCoverage
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

abbrev openingRate : ENNReal := 1/2^164+1/2^141

def singleEligible (role : Fin 4) (p : ExternalPacket) : Prop :=
  (SingleOpeningFieldExposure.select OracleProgramMachine.step p).isSome ∨
    (SingleOpeningProfileColumnExposure.select (singleTarget ctx role) OracleProgramMachine.step p).isSome

/-- A single-opening field or column test is charged exactly at parser-selected
reads. All profile metadata are represented by the target's fixed profile. -/
theorem single_prefix_charge (t : Tape) (n k : ℕ) (w : World) (role : Fin 4) (dummy : Digest) :
    let p := primitivePrefix ctx.bundle (setup ctx key decode) a t n k
    (law[|{o | (p o).run = (p w).run}]) {o | singleAt ctx key decode a (t,o) n k role dummy} ≤
      if singleEligible ctx role (p w).run then openingRate else 0 := by
  intro p
  let target := singleTarget ctx role
  let origin := singleOrigin ctx role
  let cal := singleRole ctx role
  let r := NativeBrakedownCalibration.radius .goldilocks cal
  let step := @OracleProgramMachine.step PrivateCoinByteMachine.State
  have replay := primitive_replay ctx.bundle (setup ctx key decode) a t n k
  have compat := single_matches ctx role
  have valid := SingleOpeningCalibration.radius_valid target origin cal compat
  rw [show {o | singleAt ctx key decode a (t,o) n k role dummy} =
      {o | SingleOpeningFieldProximity.event dummy target origin.primitive r target.transcript.profile step (p o).run o} ∪
      {o | SingleOpeningProfileColumnExposure.event dummy target origin.primitive target.transcript.profile step (p o).run r o} from rfl]
  apply (measure_union_le _ _).trans
  apply (add_le_add (SingleOpeningFieldProximity.conditional_bound dummy target origin.primitive r target.transcript.profile step replay w valid.1 valid.2)
    (SingleOpeningProfileColumnExposure.conditional_bound replay dummy target origin.primitive target.transcript.profile step w r)).trans
  split
  next yes =>
    apply (add_le_add (SingleOpeningCalibration.field_risk_le_loss dummy target origin r step _)
      (SingleOpeningProfileColumnExposure.risk_le_loss dummy target origin.primitive step _ r)).trans
    rw [SingleOpeningCalibration.combined target origin origin.primitive r,compat.width,compat.height,compat.message]
    apply (GoldPBSArithmeticCalibration.opening_coe cal target.parameters.queries.val).ge.trans
    have bound := ENNReal.coe_le_coe.mpr (GoldPBSArithmeticCalibration.opening_le cal _ compat.queries)
    simpa only [ENNReal.coe_add,ENNReal.coe_div (by positivity : (2 : NNReal)^164 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^141 ≠ 0),ENNReal.coe_pow,ENNReal.coe_ofNat,ENNReal.coe_one] using bound
  next no =>
    have f : SingleOpeningFieldExposure.select step (p w).run = none := by
      cases h : SingleOpeningFieldExposure.select step (p w).run with
      | none => rfl
      | some v => exact False.elim (no (Or.inl (by change (SingleOpeningFieldExposure.select step _).isSome = true; rw [h]; rfl)))
    have c : SingleOpeningProfileColumnExposure.select target step (p w).run = none := by
      cases h : SingleOpeningProfileColumnExposure.select target step (p w).run with
      | none => rfl
      | some v => exact False.elim (no (Or.inr (by change (SingleOpeningProfileColumnExposure.select target step _).isSome = true; rw [h]; rfl)))
    change SingleOpeningFieldProximity.risk dummy target origin.primitive r step (p w).run +
      SingleOpeningProfileColumnExposure.risk dummy target origin.primitive step (p w).run r ≤ 0
    simp only [SingleOpeningFieldProximity.risk,SingleOpeningProfileColumnExposure.risk,f,c,zero_add,le_refl]

inductive OpeningKind where
  | single | batch
  deriving DecidableEq

instance : Fintype OpeningKind := ⟨{.single,.batch},fun kind => by cases kind <;> decide⟩

def openingEligible (kind : OpeningKind) (role : Fin 4) : ExternalPacket → Prop :=
  match kind with
  | .single => singleEligible ctx role
  | .batch => batchEligible ctx role

def openingGate (kind : OpeningKind) (role : Fin 4) (n k : ℕ) : Set (Tape × World) :=
  {e | openingEligible ctx kind role (batchPacket ctx key decode a e n k)}

theorem openingGate_measurable (kind : OpeningKind) (role : Fin 4) (n k : ℕ) :
    MeasurableSet (openingGate ctx key decode a kind role n k) :=
  PrivateCoinScores.event_measurable (fun t => primitive_replay ctx.bundle (setup ctx key decode) a t n k)
    (primitive_finite _ _ _ n k) (openingEligible ctx kind role)

def openingHit (kind : OpeningKind) (role : Fin 4) (n k : ℕ) (dummy : Digest) : Set (Tape × World) :=
  match kind with
  | .single => {e | singleAt ctx key decode a e n k role dummy}
  | .batch => {e | batchAt ctx key decode a e n k role dummy}

theorem opening_hit_rate (coins : Measure Tape) (kind : OpeningKind) (role : Fin 4) (n k : ℕ) (dummy : Digest) :
    let μ := coins.prod law
    μ (openingHit ctx key decode a kind role n k dummy) ≤ openingRate * μ (openingGate ctx key decode a kind role n k) := by
  intro μ
  let pre := setup ctx key decode
  let p := fun t => primitivePrefix ctx.bundle pre a t n k
  have hm := openingGate_measurable ctx key decode a kind role n k
  cases kind with
  | batch =>
    apply (measure_mono (t := openingGate ctx key decode a .batch role n k ∩ {e | batchAt ctx key decode a e n k role dummy})
      (fun e h => ⟨batchAt_eligible ctx key decode a e n k role dummy h,h⟩)).trans
    apply gated_batch_product ctx key decode a coins n k role dummy _ hm
    intro t w other same
    exact congrArg (batchEligible ctx role) same |>.to_iff
  | single =>
    let target := singleTarget ctx role
    let o := singleOrigin ctx role
    let r := NativeBrakedownCalibration.radius .goldilocks (singleRole ctx role)
    let step := @OracleProgramMachine.step PrivateCoinByteMachine.State
    have replay := fun t => primitive_replay ctx.bundle pre a t n k
    have slices (t) : MeasurableSet {w | singleHazard ctx role dummy (p t w).run w} :=
      (SingleOpeningFieldProximity.event_measurable dummy target o.primitive r target.transcript.profile step (replay t)).union
      (SingleOpeningProfileColumnExposure.event_measurable (replay t) dummy target o.primitive target.transcript.profile step r)
    have measured := measurable_packet_slices p replay (primitive_finite _ _ _ n k) (singleHazard ctx role dummy) slices
    change (coins.prod law) {e | singleHazard ctx role dummy (p e.1 e.2).run e.2} ≤ openingRate * (coins.prod law) _
    rw [Measure.prod_apply measured,Measure.prod_apply hm,←lintegral_const_mul' _ _ (by finiteness)]
    apply lintegral_mono
    intro t
    apply (OracleHistoryComposition.event_le_packetCharge (replay t) law
      {w | singleAt ctx key decode a (t,w) n k role dummy}
      (fun packet => if singleEligible ctx role packet then openingRate else 0) (fun w => single_prefix_charge ctx key decode a t n k w role dummy)).trans
    change (∫⁻ w, (if singleEligible ctx role (p t w).run then openingRate else 0) ∂law) ≤
      openingRate * law {w | singleEligible ctx role (p t w).run}
    exact (lintegral_indicator_const (OracleExecutionLaw.event_measurable (replay t) (singleEligible ctx role)) openingRate).le

def singleReceiptCharge (e : Tape × World) (n k : ℕ) : ENNReal :=
  SingleOpeningEarlyReceiptBound.risk OracleProgramMachine.step (batchPacket ctx key decode a e n k)

theorem single_receipt_bound (coins : Measure Tape) (n k : ℕ) :
    (coins.prod law) {e | singleEarlyAt ctx key decode a e n k} ≤
      ∫⁻ t, ∫⁻ w, singleReceiptCharge ctx key decode a (t,w) n k ∂law ∂coins := by
  let pre := setup ctx key decode
  let p := fun t => primitivePrefix ctx.bundle pre a t n k
  let replay := fun t => primitive_replay ctx.bundle pre a t n k
  let id : Digest := fun _ => 0
  let test := SingleOpeningEarlyReceiptBound.event id (@OracleProgramMachine.step PrivateCoinByteMachine.State)
  have hm := measurable_packet_slices p replay (primitive_finite ctx.bundle pre a n k) test
    (fun t => SingleOpeningEarlyReceiptBound.event_measurable (replay t) id OracleProgramMachine.step)
  change (coins.prod law) {e : Tape × World | test (p e.1 e.2).run e.2} ≤ _
  rw [Measure.prod_apply hm]
  exact lintegral_mono (fun t => SingleOpeningEarlyReceiptBound.averaged_bound (replay t) id OracleProgramMachine.step)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
