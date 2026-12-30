module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalBatch
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (run)
open MeasureTheory ProbabilityTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

def batchAt (e : Tape × World) (n fuel : ℕ) (role : Fin 4) (dummy : Digest) : Prop :=
  let pre := setup ctx key decode
  let id := fun i : Fin 64 => ((run pre e.2).run.1.publicData[i.val]?).getD 0
  let p := (primitivePrefix ctx.bundle pre a e.1 n fuel e.2).run
  let x := ClassicalGoldRoleBundle.target ctx.bundle role
  let r := NativeBrakedownCalibration.radius .goldilocks x.role
  NativeGoldBatchFieldProximity.event dummy x.ctx x.primitive r id OracleProgramMachine.step p e.2 ∨
    NativeGoldBatchProfileColumnExposure.event dummy x.ctx x.primitive id OracleProgramMachine.step p r e.2

/-- A gate decided from the packet before the next primitive retains the
native conditional rate. The gate may depend on the private tape. -/
theorem gated_batch_probability (t : Tape) (n fuel : ℕ) (role : Fin 4) (dummy : Digest)
    (gate : Set World) (meas : MeasurableSet gate)
    (fixed : ∀ w other, (primitivePrefix ctx.bundle (setup ctx key decode) a t n fuel other).run =
      (primitivePrefix ctx.bundle (setup ctx key decode) a t n fuel w).run → (other ∈ gate ↔ w ∈ gate)) :
    law {w | w ∈ gate ∧ batchAt ctx key decode a (t,w) n fuel role dummy} ≤
      (1/(2 : ENNReal)^164 + 1/2^141) * law gate := by
  classical
  let p := primitivePrefix ctx.bundle (setup ctx key decode) a t n fuel
  let rate : ENNReal := 1/2^164+1/2^141
  let active := fun packet => ∃ w, (p w).run = packet ∧ w ∈ gate
  have active_eq (w : World) : active (p w).run ↔ w ∈ gate :=
    ⟨fun ⟨other,s,h⟩ => (fixed w other s).mp h,fun h => ⟨w,rfl,h⟩⟩
  have replay := primitive_replay ctx.bundle (setup ctx key decode) a t n fuel
  apply (OracleHistoryComposition.event_le_packetCharge replay law _ (fun packet => if active packet then rate else 0) ?_).trans
  · have eqn : (fun w => if active (p w).run then rate else 0) =
        gate.indicator (fun _ => rate) := by
      funext w
      simp only [active_eq,Set.indicator]
    rw [eqn,lintegral_indicator_const meas]
  · intro w
    change _ ≤ if active (p w).run then rate else 0
    by_cases yes : w ∈ gate
    · rw [ite_eq_left ((active_eq w).mpr yes)]
      refine (measure_mono ?_).trans (native_batch_prefix ctx key decode a t n fuel w role dummy)
      exact fun _ h => h.2
    · rw [ite_eq_right (fun h => yes ((active_eq w).mp h))]
      rw [NativeShakeProjection.conditional_event_congr replay w _ (fun _ => False) (fun other same =>
        ⟨fun h => yes ((fixed w other same).mp h.1),False.elim⟩)]
      simp

theorem submitted_batch_probability (t : Tape) (n fuel : ℕ) (role : Fin 4) (dummy : Digest) :
    let send := sent ctx.bundle (setup ctx key decode) a n
    law {w | (t,w) ∈ send ∧ batchAt ctx key decode a (t,w) n fuel role dummy} ≤
      (1/(2 : ENNReal)^164 + 1/2^141) * law {w | (t,w) ∈ send} := by
  intro send
  let pre := setup ctx key decode
  let p := primitivePrefix ctx.bundle pre a t n fuel
  apply gated_batch_probability ctx key decode a t n fuel role dummy {w | (t,w) ∈ send}
    ((sent_measurable ctx.bundle pre a n).preimage (measurable_const.prodMk measurable_id))
  intro w other same
  have agree := (primitive_replay ctx.bundle pre a t n fuel).truthful other
  rw [same] at agree
  have sub : (run (prefixProgram ctx.bundle pre a t n) w).run.2 ⊆ (p w).run.2 := by
    dsimp only [p,primitivePrefix]
    rw [ObservationReplay.run_bind]
    exact List.subset_append_left _ _
  have old := (OracleProgram.run_replay (prefixProgram ctx.bundle pre a t n)).replay w other
    (fun obs h => agree obs (sub h))
  have equal := congrArg (fun r => calls a r.1.2) old
  simp only [prefix_value (e := (t,w)),prefix_value (e := (t,other))] at equal
  exact congrArg (· = true) equal |>.to_iff

/-- For one specified primitive position and role per tick, the union of
actual parsed batch failures on submitted calls is paid by the attacker.
A measurable subevent can be used even if its first causal witness is hidden. -/
theorem batch_lifetime_work (coins : Measure Tape) (fuel : ℕ → ℕ) (role : ℕ → Fin 4) (dummy : Digest)
    (event : Set (Tape × World)) (meas : MeasurableSet event)
    (cover : ∀ e ∈ event, ∃ n, e ∈ sent ctx.bundle (setup ctx key decode) a n ∧
      batchAt ctx key decode a e n (fuel n) (role n) dummy) :
    (coins.prod law) event ≤ (1/(2 : ENNReal)^164 + 1/2^141) *
      expectedServiceWork ctx.bundle (setup ctx key decode) a (coins.prod law) := by
  let pre := setup ctx key decode
  let rate : ENNReal := 1/2^164+1/2^141
  let cost := fun n (t : Tape) => law {w | (t,w) ∈ sent ctx.bundle pre a n}
  have sliced (t : Tape) : law (Prod.mk t ⁻¹' event) ≤ rate * ∑' n, cost n t := by
    have sub : Prod.mk t ⁻¹' event ⊆ ⋃ n, {w | (t,w) ∈ sent ctx.bundle pre a n ∧ batchAt ctx key decode a (t,w) n (fuel n) (role n) dummy} := by
      intro w member
      exact Set.mem_iUnion.mpr (cover (t,w) member)
    apply ((measure_mono sub).trans (measure_iUnion_le _)).trans
    rw [←ENNReal.tsum_mul_left]
    exact tsum_le_tsum (fun n => submitted_batch_probability ctx key decode a t n (fuel n) (role n) dummy)
  rw [Measure.prod_apply meas]
  apply (lintegral_mono sliced).trans
  have costMeas (n : ℕ) : Measurable (cost n) := measurable_measure_prodMk_left (ν := law) (sent_measurable ctx.bundle pre a n)
  rw [lintegral_const_mul' _ _ (by dsimp [rate]; finiteness),
    lintegral_tsum (fun n => (costMeas n).aemeasurable)]
  apply mul_le_mul' le_rfl
  have value (n) : (∫⁻ t, cost n t ∂coins) = (coins.prod law) (sent ctx.bundle pre a n) := by
    rw [Measure.prod_apply (sent_measurable ctx.bundle pre a n)]
    rfl
  simp_rw [value]
  exact submissions_le ctx.bundle pre a (coins.prod law)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
