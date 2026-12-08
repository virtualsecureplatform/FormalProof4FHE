module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVolumePrefix
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open OracleProgram (Program run runPrefix Request)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World law)
open MeasureTheory
noncomputable section

private def observationRequest : Observation → Request
  | .start input => .start input
  | .output input offset values => .read input offset values.length
  | .hash input _ => .hash input

private theorem request_at {A : Type} (p : Program A) (w : World) (pos : ℕ) :
    CausalSeedExposure.request OracleProgramMachine.step (runPrefix pos p w).run.1 =
      ((run p w).run.2[pos]?).map observationRequest := by
  induction p generalizing pos with
  | pure => cases pos <;> rfl
  | start k next ih => cases pos with
    | zero => rfl
    | succ pos => exact ih pos
  | hash k next ih => cases pos with
    | zero => rfl
    | succ pos => exact ih _ pos
  | read k off count next ih => cases pos with
    | zero =>
      change some (Request.read k off count) = some (Request.read k off (InputIndexedOracle.bytes w k off count).length)
      rw [InputIndexedOracle.bytes_length]
    | succ pos => exact ih _ pos

section
variable {A B : Type} {p : Program A} {q : Program B} {w : World}
    (same : (run p w).run.2 = (run q w).run.2)
include same

theorem trace_prefix_agrees (pos : ℕ) : (runPrefix pos p w).run.2 = (runPrefix pos q w).run.2 := by
  rw [ReceiptProgramObservation.history,ReceiptProgramObservation.history,same]

theorem trace_request_agrees (pos : ℕ) : CausalSeedExposure.request OracleProgramMachine.step (runPrefix pos p w).run.1 =
    CausalSeedExposure.request OracleProgramMachine.step (runPrefix pos q w).run.1 := by rw [request_at,request_at,same]

theorem trace_first_agrees (pos : ℕ) : CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix pos p w).run =
    CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix pos q w).run := by
  simp only [CausalStreamExposure.firstRead,trace_request_agrees same pos,trace_prefix_agrees same pos]

theorem trace_first_at {k : Input} (first : ProgramFirstStreamRead.First p w k) :
    ∃ dest : ProgramFirstStreamRead.First q w k, dest.position = first.position := by
  apply ProgramStreamReadCoverage.first
  rw [←trace_first_agrees same]
  exact first.selected

theorem trace_reference_agrees :
    (ProgramParentSeedCollision.Bad p w ↔ ProgramParentSeedCollision.Bad q w) ∧
    (ProgramContextTarget.Bad p w ↔ ProgramContextTarget.Bad q w) ∧
    (ProgramReceiptCoverage.Bad p w ↔ ProgramReceiptCoverage.Bad q w) ∧
    (ProgramReceiptCollision.Bad p w ↔ ProgramReceiptCollision.Bad q w) := by
  simp only [ProgramParentSeedCollision.Bad,ParentSeedCollisionRisk.event,ParentSeedCollisionRisk.select,
    ProgramContextTarget.Bad,ContextTargetRisk.event,ContextTargetRisk.select,ProgramReceiptCoverage.Bad,
    FreshReceiptTargetRisk.event,FreshReceiptTargetRisk.select,ProgramReceiptCollision.Bad,ReceiptCollisionRisk.event,
    ReceiptCollisionRisk.select,trace_request_agrees same,trace_prefix_agrees same,trace_first_agrees same,
    iff_self,and_self]

theorem trace_other_agrees : GlobalReferenceBad.OtherBad p w ↔ GlobalReferenceBad.OtherBad q w := by
  obtain ⟨a,b,c,d⟩ := trace_reference_agrees same
  simp only [GlobalReferenceBad.OtherBad,a,b,c,d]

theorem trace_equality {width vars : ℕ} (family : FirstReadMissKernel.Family width vars)
    (h : FirstReadMissKernel.Event family p w) : FirstReadMissKernel.Event family q w := by
  obtain ⟨input,f,tab,listed,miss⟩ := h
  obtain ⟨g,pos⟩ := trace_first_at same f
  exact ⟨input,g,tab,by rw [pos,←trace_prefix_agrees same]; exact listed,miss⟩

end

open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key setup)
open ConstructedGoldPbsExternalPacketCodec (decode)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open PrivateCoinByteMachine (State)
open PrivateCoinReplay (Tape)

variable {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine)
    (profile : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512)
include profile single batch small

/-- Any program-level security event determined by its executed log inherits
the attacker-work bound, regardless of the type of its return value. -/
theorem clean_program_risk_on (coins : Measure Tape) (keep : Tape × World → Prop)
    (event : {A : Type} → Program A → World → Prop) (rate : ENNReal)
    (clean : ∀ e, keep e → ∀ n, ¬Slow (history ctx.bundle (setup ctx key (decode initial)) a e n) e.2)
    (continued : ∀ e n, keep e → event (prefixProgram ctx.bundle (setup ctx key (decode initial)) a e.1 n) e.2 →
      event (prefixProgram ctx.bundle (setup ctx key (decode initial)) a e.1 (n+1)) e.2)
    (transport : ∀ {A B : Type} (p : Program A) (q : Program B) w,
      (run p w).run.2 = (run q w).run.2 → event p w → event q w)
    (bounded : ∀ p : Program (Option (Deployment M × State)),
      law {w | event p w} ≤ rate*∫⁻ w, (observationWork (run p w).run.2 : ENNReal) ∂law) :
    let pre := setup ctx key (decode initial)
    let μ := coins.prod law
    μ {e | keep e ∧ ∃ n, event (prefixProgram ctx.bundle pre a e.1 n) e.2} ≤
      (rate*2^28)*expectedServiceWork ctx.bundle pre a μ := by
  intro pre μ
  let test := fun log w => ∃ p : Program (Deployment M × State), (run p w).run.2 = log ∧ event p w
  have iffAt (e : Tape × World) (n : ℕ) : test (history ctx.bundle pre a e n) e.2 ↔
      event (prefixProgram ctx.bundle pre a e.1 n) e.2 := by
    exact ⟨fun ⟨p,eq,h⟩ => transport p _ e.2 eq h,fun h => ⟨_,rfl,h⟩⟩
  apply (measure_mono (t := {e | keep e ∧ ∃ n, test (history ctx.bundle pre a e n) e.2}) ?_).trans
    (clean_volume_risk_on ctx key initial a profile single batch small coins keep test rate clean ?_ ?_)
  · rintro e ⟨ok,n,h⟩; exact ⟨ok,n,(iffAt e n).mpr h⟩
  · intro e n ok h; exact (iffAt e _).mpr (continued e n ok ((iffAt e n).mp h))
  · intro p
    exact (measure_mono (s := {w | test (run p w).run.2 w}) (t := {w | event p w}) (fun w ⟨q,eq,h⟩ => transport q p w eq h)).trans (bounded p)

/-- All four shared reference hazards, including receipt preimages,
collisions, parent seeds and profile contexts, now charge caller work. -/
theorem clean_reference_risk (coins : Measure Tape) :
    let pre := setup ctx key (decode initial)
    let μ := coins.prod law
    μ {e | (∀ n, ¬Slow (history ctx.bundle pre a e n) e.2) ∧
      ∃ n, GlobalReferenceBad.OtherBad (prefixProgram ctx.bundle pre a e.1 n) e.2} ≤
      ((1/(2 : ENNReal)^159)*2^28)*expectedServiceWork ctx.bundle pre a μ := by
  apply clean_program_risk_on ctx key initial a profile single batch small coins _ (@GlobalReferenceBad.OtherBad) _
    (fun _ h => h) _ (fun _ _ _ eq h => (trace_other_agrees eq).mp h) program_reference_risk
  intro e n _ h
  exact ReferenceContinuation.other _ _ _ h

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
