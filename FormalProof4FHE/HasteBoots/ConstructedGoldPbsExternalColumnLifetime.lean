module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalColumns
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (Bundle)
open NativeBrakedownCalibration (Role height message radius)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open MeasureTheory ProbabilityTheory
noncomputable section

/-- One pair of columns with a witnessed disagreement, fixed at the selected
prefix. A type of symbols is fixed before the experiment. -/
structure ColumnOpportunity (Symbol : Type) where
  role : Role
  transcript : NativeTranscript.Transcript
  label : Input
  domain : NativeUsizeMessage.Usize
  count : NativeUsizeMessage.Usize
  raw : ℕ → Symbol
  claimed : ℕ → Symbol
  delta : ℕ

variable {Symbol : Type} [DecidableEq Symbol]

def ColumnOpportunity.Eligible (c : ColumnOpportunity Symbol) : Prop :=
  NativeIndexRequest.check c.domain c.count = true ∧ c.domain.val = 2^(height .goldilocks c.role) ∧
  544 ≤ c.count.val ∧ c.delta ≤ hammingDist (fun i : Fin (2^(height .goldilocks c.role)) => c.raw i.val)
    (fun i => c.claimed i.val) ∧
  (c.delta = PCSParameters.distance (height .goldilocks c.role) (message .goldilocks c.role) - radius .goldilocks c.role ∨
    c.delta = radius .goldilocks c.role + 1)

def columnMiss (c : ColumnOpportunity Symbol) (w : World) : Prop :=
  (NativeIndexFirstReadLaw.values (height .goldilocks c.role) c.transcript c.label c.domain c.count w).elim False
    (fun draw => ∀ _ : Unit, ColumnOpening.Agrees (fun i => c.raw i.val) (fun i => c.claimed i.val) draw)

abbrev ExternalPacket := (OracleProgram.Program PrivateCoinByteMachine.State ⊕ PrivateCoinByteMachine.State) × List NativeTranscript.Observation

def selectedMiss (select : ExternalPacket → Option (ColumnOpportunity Symbol)) (p : ExternalPacket) (w : World) : Prop :=
  match select p with
  | none => False
  | some c => c.Eligible ∧ CausalStreamExposure.seen p.2 (NativePrequeryIndexLaw.requestInput c.transcript c.label c.domain c.count) = false ∧ columnMiss c w

variable {M : Type} (bundle : Bundle) (setup : OracleProgram.Program (Deployment M)) (a : Machine) (t : Tape)

theorem selected_columns_bound (n fuel : ℕ) (select : ExternalPacket → Option (ColumnOpportunity Symbol)) :
    let past := primitivePrefix bundle setup a t n fuel
    law {w | selectedMiss select (past w).run w} ≤
      (1/(2 : ENNReal)^141) * law {w | (select (past w).run).isSome} := by
  classical
  intro past
  let active := {w | (select (past w).run).isSome = true}
  let rate : ENNReal := 1/2^141
  let charge := fun p => if (select p).isSome then rate else 0
  have replay := primitive_replay bundle setup a t n fuel
  apply (OracleHistoryComposition.event_le_packetCharge replay law _ charge ?_).trans
  · have meas : MeasurableSet active := OracleExecutionLaw.event_measurable replay (fun p => (select p).isSome = true)
    have eqn : (fun w => charge (past w).run) = active.indicator (fun _ => rate) := by
      funext w
      simp only [active,Set.indicator,Set.mem_ofPred_eq,charge]
    rw [eqn,lintegral_indicator_const meas]
  · intro w
    rw [NativeShakeProjection.conditional_event_congr replay w _ (fun other => selectedMiss select (past w).run other)
      (fun other same => by rw [same])]
    change _ ≤ charge (past w).run
    cases h : select (past w).run with
    | none => simp [selectedMiss,h,charge]
    | some c =>
      simp only [selectedMiss,h,charge,Option.isSome_some,ite_true]
      by_cases eligible : c.Eligible
      swap
      · simp [eligible]
      simp only [eligible,true_and]
      obtain ⟨valid,power,quota,distance,branch⟩ := eligible
      by_cases fresh : CausalStreamExposure.seen (past w).run.2 (NativePrequeryIndexLaw.requestInput c.transcript c.label c.domain c.count) = false
      · simp only [fresh,true_and]
        exact fresh_columns_le_141 bundle setup a t n fuel w c.role c.transcript c.label c.domain c.count
          valid power quota fresh (fun _ : Unit => fun i => c.raw i.val) (fun _ : Unit => fun i => c.claimed i.val) c.delta ⟨(),distance⟩ branch
      · simp [fresh]

/-- Enumerate all candidate selection sites, including different offsets in
one call. Repeated selections and branches need no independence hypothesis. -/
theorem selected_columns_lifetime (tick fuel : ℕ → ℕ) (select : ℕ → ExternalPacket → Option (ColumnOpportunity Symbol)) :
    let past := fun i => primitivePrefix bundle setup a t (tick i) (fuel i)
    law {w | ∃ i, selectedMiss (select i) (past i w).run w} ≤
      (1/(2 : ENNReal)^141) * ∑' i, law {w | (select i (past i w).run).isSome} := by
  intro past
  rw [show {w | ∃ i, selectedMiss (select i) (past i w).run w} =
    ⋃ i, {w | selectedMiss (select i) (past i w).run w} by ext; simp]
  apply (measure_iUnion_le _).trans
  rw [←ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun i => selected_columns_bound bundle setup a t (tick i) (fuel i) (select i))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
