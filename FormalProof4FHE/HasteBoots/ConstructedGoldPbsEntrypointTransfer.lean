module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAdaptiveRisk
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key setup)
open ConstructedGoldPbsExternalPacketCodec (decode)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (State initialise tick)
open OracleProgram (run)
open MeasureTheory
noncomputable section

/-- Run the same caller with the deployment's public bytes and a supplied
entrypoint verdict. The caller pays for each submitted byte and service tick. -/
def entrypointCallerState (a : Machine) (publicBytes : World → Input)
    (verdict : World → Input → Bool) (e : Tape × World) : Nat → State
  | 0 => initialise a.code a.privateData
  | n+1 =>
    let s := entrypointCallerState a publicBytes verdict e n
    if calls a s then
      let bytes := s.machine.tapes 0
      ⟨ClosedByteMachine.setRegister (ClosedByteMachine.charge s.machine (1+bytes.length)) 0
        (if verdict e.2 bytes then 1 else 0),s.cursor⟩
    else (run (tick a.code (publicBytes e.2) e.1 s) e.2).run.1

theorem entrypoint_caller_state_eq_on_calls {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle)
    (pre : OracleProgram.Program (Deployment M)) (a : Machine)
    (publicBytes : World → Input) (verdict : World → Input → Bool)
    (publicEq : ∀ world, publicBytes world = (run pre world).run.1.publicData)
    (verdictEq : ∀ e n, let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true →
        verdict e.2 (s.machine.tapes 0) = response bundle (run pre e.2).run.1 (s.machine.tapes 0) e.2)
    (e : Tape × World) (n : Nat) :
    entrypointCallerState a publicBytes verdict e n = state bundle (run pre e.2).run.1 a e n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [entrypointCallerState,state,advance,← ih,publicEq]
    by_cases sent : calls a (entrypointCallerState a publicBytes verdict e n) = true
    · simp only [ite_eq_left sent, verdictEq e n sent]
    · simp only [ite_eq_right sent]

theorem entrypoint_caller_state_eq {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle)
    (pre : OracleProgram.Program (Deployment M)) (a : Machine)
    (publicBytes : World → Input) (verdict : World → Input → Bool)
    (publicEq : ∀ world, publicBytes world = (run pre world).run.1.publicData)
    (verdictEq : ∀ world request, verdict world request = response bundle (run pre world).run.1 request world)
    (e : Tape × World) (n : Nat) :
    entrypointCallerState a publicBytes verdict e n = state bundle (run pre e.2).run.1 a e n := by
  exact entrypoint_caller_state_eq_on_calls bundle pre a publicBytes verdict publicEq
    (fun e _ _ => verdictEq e.2 _) e n

/-- Transfer the lifetime bound to a supplied entrypoint once its public
bytes, verdicts, and accepted incorrect claims refine the calibrated model. -/
theorem calibrated_entrypoint_adaptive_work_128_on_calls {M : Type} (ctx : Context M) (key : Key)
    (initial : M) (a : Machine) (coins : Measure Tape)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (profile : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512)
    (publicBytes : World → Input) (verdict : World → Input → Bool)
    (incorrect : World → Input → Prop)
    (publicEq : ∀ world, publicBytes world = (run (setup ctx key (decode initial)) world).run.1.publicData)
    (verdictEq : ∀ e n, let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true →
        verdict e.2 (s.machine.tapes 0) =
          response ctx.bundle (run (setup ctx key (decode initial)) e.2).run.1 (s.machine.tapes 0) e.2)
    (claimRefinement : ∀ world request, verdict world request = true → incorrect world request →
      let d := (run (setup ctx key (decode initial)) world).run.1
      ∃ decoded mem, d.decode request = some (decoded,mem) ∧
        ConstructedGoldPbsExperiment.claimedOutput decoded.statement ≠ (reference d decoded).output) :
    let μ := coins.prod law
    (2 : ENNReal)^128 * μ {e | ∃ n,
      let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true ∧ verdict e.2 (s.machine.tapes 0) = true ∧ incorrect e.2 (s.machine.tapes 0)} ≤
      ∫⁻ e, ⨆ n : Nat, ((entrypointCallerState a publicBytes verdict e n).work : ENNReal) ∂μ := by
  classical
  intro μ
  let pre := setup ctx key (decode initial)
  have caller := entrypoint_caller_state_eq_on_calls ctx.bundle pre a publicBytes verdict publicEq verdictEq
  have reflected : {e | ∃ n,
      let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true ∧ verdict e.2 (s.machine.tapes 0) = true ∧ incorrect e.2 (s.machine.tapes 0)} ⊆
      {e | ∃ n, badAt ctx.bundle pre a e n} := by
    rintro e ⟨n,sent,accepted,wrong⟩
    let s := state ctx.bundle (run pre e.2).run.1 a e n
    change calls a (entrypointCallerState a publicBytes verdict e n) = true at sent
    have same := verdictEq e n sent
    rw [caller e n] at sent accepted wrong same
    obtain ⟨decoded,mem,parsed,mismatch⟩ := claimRefinement e.2 (s.machine.tapes 0) accepted wrong
    have passed : passes ctx.bundle decoded mem e.2 := by
      rw [same,response,parsed] at accepted
      exact of_decide_eq_true accepted
    exact ⟨n,sent,decoded,mem,parsed,passed,mismatch⟩
  have work : expectedServiceWork ctx.bundle pre a μ =
      ∫⁻ e, ⨆ n : Nat, ((entrypointCallerState a publicBytes verdict e n).work : ENNReal) ∂μ := by
    simp only [expectedServiceWork,caller]
  rw [← work]
  exact (mul_le_mul_of_nonneg_left (measure_mono reflected) (by positivity)).trans
    (calibrated_adaptive_work_128 ctx key initial a coins cache reachable backend profile single batch small)


/-- Transfer the lifetime bound using pointwise verdict correspondence. -/
theorem calibrated_entrypoint_adaptive_work_128 {M : Type} (ctx : Context M) (key : Key)
    (initial : M) (a : Machine) (coins : Measure Tape)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (profile : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512)
    (publicBytes : World → Input) (verdict : World → Input → Bool)
    (incorrect : World → Input → Prop)
    (publicEq : ∀ world, publicBytes world = (run (setup ctx key (decode initial)) world).run.1.publicData)
    (verdictEq : ∀ world request, verdict world request =
      response ctx.bundle (run (setup ctx key (decode initial)) world).run.1 request world)
    (claimRefinement : ∀ world request, verdict world request = true → incorrect world request →
      let d := (run (setup ctx key (decode initial)) world).run.1
      ∃ decoded mem, d.decode request = some (decoded,mem) ∧
        ConstructedGoldPbsExperiment.claimedOutput decoded.statement ≠ (reference d decoded).output) :
    let μ := coins.prod law
    (2 : ENNReal)^128 * μ {e | ∃ n,
      let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true ∧ verdict e.2 (s.machine.tapes 0) = true ∧ incorrect e.2 (s.machine.tapes 0)} ≤
      ∫⁻ e, ⨆ n : Nat, ((entrypointCallerState a publicBytes verdict e n).work : ENNReal) ∂μ := by
  exact calibrated_entrypoint_adaptive_work_128_on_calls ctx key initial a coins cache reachable backend
    profile single batch small publicBytes verdict incorrect publicEq
    (fun e _ _ => verdictEq e.2 _) claimRefinement

/-- Transfer the ideal adaptive bound through a one-sided comparison of
the same false-acceptance event under the two oracle distributions.
The budget can be the ideal expected work or any upper bound for it. -/
theorem calibrated_entrypoint_deployment_risk {M : Type} (ctx : Context M) (key : Key)
    (initial : M) (a : Machine) (coins : Measure Tape)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (profile : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512)
    (publicBytes : World → Input) (verdict : World → Input → Bool)
    (incorrect : World → Input → Prop)
    (publicEq : ∀ world, publicBytes world = (run (setup ctx key (decode initial)) world).run.1.publicData)
    (verdictEq : ∀ world request, verdict world request =
      response ctx.bundle (run (setup ctx key (decode initial)) world).run.1 request world)
    (claimRefinement : ∀ world request, verdict world request = true → incorrect world request →
      let d := (run (setup ctx key (decode initial)) world).run.1
      ∃ decoded mem, d.decode request = some (decoded,mem) ∧
        ConstructedGoldPbsExperiment.claimedOutput decoded.statement ≠ (reference d decoded).output)
    (deploymentWorlds : Measure World) (advantage budget : ENNReal) :
    let bad : Set (Tape × World) := {e | ∃ n,
      let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true ∧ verdict e.2 (s.machine.tapes 0) = true ∧ incorrect e.2 (s.machine.tapes 0)}
    (coins.prod deploymentWorlds) bad ≤ (coins.prod law) bad + advantage →
    (∫⁻ e, ⨆ n : Nat, ((entrypointCallerState a publicBytes verdict e n).work : ENNReal)
      ∂(coins.prod law)) ≤ budget →
    (coins.prod deploymentWorlds) bad ≤ budget / (2 : ENNReal)^128 + advantage := by
  intro bad comparison workBound
  have ideal := calibrated_entrypoint_adaptive_work_128 ctx key initial a coins cache reachable
    backend profile single batch small publicBytes verdict incorrect publicEq verdictEq claimRefinement
  refine comparison.trans (add_le_add ?_ le_rfl)
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))).2
  simpa only [mul_comm] using ideal.trans workBound


/-- Replace the SHA-512 answers while retaining all ideal SHAKE coordinates. -/
def replaceSha512 (digest : Input → Fin 64 → InputIndexedOracle.Byte) (world : World) : World :=
  fun coordinate => match coordinate with
    | .inl query => world (.inl query)
    | .inr (input, position) => digest input position

/-- Replace the SHAKE answers while retaining all SHA-512 coordinates. -/
def replaceShake (squeeze : Input → Nat → InputIndexedOracle.Byte) (world : World) : World :=
  fun coordinate => match coordinate with
    | .inl (input, position) => squeeze input position
    | .inr query => world (.inr query)

theorem replaceSha512_measurable (digest : Input → Fin 64 → InputIndexedOracle.Byte) :
    Measurable (replaceSha512 digest) := by
  apply measurable_pi_iff.mpr
  intro coordinate
  cases coordinate with
  | inl query => exact measurable_pi_apply (.inl query : InputIndexedOracle.Coordinate)
  | inr query => exact measurable_const

theorem replaceShake_measurable (squeeze : Input → Nat → InputIndexedOracle.Byte) :
    Measurable (replaceShake squeeze) := by
  apply measurable_pi_iff.mpr
  intro coordinate
  cases coordinate with
  | inl query => exact measurable_const
  | inr query => exact measurable_pi_apply (.inr query : InputIndexedOracle.Coordinate)

/-- Both substitutions reconstruct a single fixed oracle world. -/
def concreteHashWorld (digest : Input → Fin 64 → InputIndexedOracle.Byte)
    (squeeze : Input → Nat → InputIndexedOracle.Byte) : World :=
  fun coordinate => match coordinate with
    | .inl (input, position) => squeeze input position
    | .inr (input, position) => digest input position

theorem map_replaceShake_map_replaceSha512 (digest : Input → Fin 64 → InputIndexedOracle.Byte)
    (squeeze : Input → Nat → InputIndexedOracle.Byte) :
    (law.map (replaceSha512 digest)).map (replaceShake squeeze) =
      Measure.dirac (concreteHashWorld digest squeeze) := by
  rw [Measure.map_map (replaceShake_measurable squeeze) (replaceSha512_measurable digest)]
  have fixed : replaceShake squeeze ∘ replaceSha512 digest =
      (fun _ : World => concreteHashWorld digest squeeze) := by
    funext world coordinate
    cases coordinate <;> rfl
  rw [fixed, Measure.map_const, measure_univ, one_smul]

/-- With fixed hash implementations, an event under the deployment
distribution has exactly the mass of its section in the caller's tape. -/
theorem fixed_world_event_mass (coins : Measure Tape) [SFinite coins]
    (world : World) (event : Set (Tape × World)) :
    (coins.prod (Measure.dirac world)) event = coins {tape | (tape, world) ∈ event} := by
  let _ : MeasurableSingletonClass InputIndexedOracle.Byte := ⟨fun _ => by trivial⟩
  rw [Measure.prod_dirac]
  exact (measurableEmbedding_prod_mk_right world).map_apply coins event

/-- Bound the deployment's increase in false acceptance by the sum of
the one-sided changes from the two hash substitutions. -/
theorem concrete_hash_event_comparison (coins : Measure Tape)
    (digest : Input → Fin 64 → InputIndexedOracle.Byte)
    (squeeze : Input → Nat → InputIndexedOracle.Byte) (bad : Set (Tape × World))
    (sha512Advantage shakeAdvantage : ENNReal) :
    let hybrid := coins.prod (law.map (replaceSha512 digest))
    let deployment := coins.prod (Measure.dirac (concreteHashWorld digest squeeze))
    hybrid bad ≤ (coins.prod law) bad + sha512Advantage →
    deployment bad ≤ hybrid bad + shakeAdvantage →
    deployment bad ≤ (coins.prod law) bad + (sha512Advantage + shakeAdvantage) := by
  intro hybrid deployment sha512Comparison shakeComparison
  exact shakeComparison.trans (by
    simpa only [add_assoc] using add_le_add sha512Comparison (le_refl shakeAdvantage))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
