
namespace HasteBootsExtractedStatement
open FormalProof4FHE.HasteBoots
open Aeneas Aeneas.Std

open HasteBootsSamplerDiagnostic in
/-- The NTT sampler and the deployment bound interpret both hash coordinates
in the same world. -/
theorem shake256_ntt_world_eq_deployment
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte) :
    shake256CoreWorld
      (fun input : InputIndexedOracle.Input => shake256ReferenceFinalize
        (input.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte))))
      shake256KeccakPermute shake256RustRateByte digest =
      ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze := by
  rw [shake256_keccak_permutation_eq]
  funext coordinate
  cases coordinate with
  | inl pair => cases pair; rfl
  | inr pair => cases pair; rfl

open Aeneas Aeneas.Std
  ConstructedGoldClassicalStandardEntry ConstructedGoldPbsExternalSetup
  ConstructedGoldPbsExternalVerifier InputIndexedOracle PrivateCoinReplay MeasureTheory in
/-- Specialize the deployment risk theorem to the modeled SHA-512
stream and the SHAKE256 byte function verified against the native reader. -/
theorem calibrated_guarded_verifier_modeled_hash_risk {M E : Type}
    (ctx : Context M) (key : Key) (a : Machine) (coins : Measure Tape)
    (publicFile : World → Slice Std.U8)
    (verify : World → Slice Std.U8 → Slice Std.U8 → core.result.Result Unit E)
    (hasAvx2 : Bool) (partition : Input → List Input)
    (complete : ∀ input, (partition input).flatten = input)
    (sha512Advantage shakeAdvantage budget : ENNReal) :
    let digest := sha512UnixX86Oracle hasAvx2 partition
    let squeeze := HasteBootsSamplerDiagnostic.shake256ReferenceSqueeze
    let verdict := fun (world : World) (bytes : Input) =>
      if fits : bytes.length ≤ Std.Usize.max then
        match observeJoinedRequest (verify world) (requestSlice bytes fits) (oracleProfileWire ctx world) with
        | .ok (some _) => true
        | _ => false
      else false
    let publicBytes := fun world => (publicFile world).val.map wireByte
    let ideal := coins.prod law
    let hybrid := coins.prod (law.map (replaceSha512 digest))
    let deployment := coins.prod (Measure.dirac (concreteHashWorld digest squeeze))
    let bad : Set (Tape × World) := {e | ∃ n,
      let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true ∧ verdict e.2 (s.machine.tapes 0) = true ∧
        calibratedJoinedByteIncorrect key (s.machine.tapes 0)}
    let expectedWork := ∫⁻ e, ⨆ n : Nat,
      ((entrypointCallerState a publicBytes verdict e n).work : ENNReal) ∂ideal
    (2 : ENNReal)^128 * ideal bad ≤ expectedWork →
    hybrid bad ≤ ideal bad + sha512Advantage →
    deployment bad ≤ hybrid bad + shakeAdvantage →
    expectedWork ≤ budget →
    deployment bad ≤ budget / (2 : ENNReal)^128 + (sha512Advantage + shakeAdvantage) :=
  calibrated_guarded_verifier_x86_stream_risk ctx key a coins publicFile verify hasAvx2 partition complete
    HasteBootsSamplerDiagnostic.shake256ReferenceSqueeze sha512Advantage shakeAdvantage budget

open Aeneas Aeneas.Std
  ConstructedGoldClassicalStandardEntry ConstructedGoldPbsExternalSetup
  ConstructedGoldPbsExternalVerifier InputIndexedOracle PrivateCoinReplay OracleProgram MeasureTheory in
/-- Derive the ideal work bound from typed verifier acceptance
correspondence and transfer it to the modeled deployment hash world. -/
theorem calibrated_typed_verifier_modeled_hash_risk {M E : Type}
    (target : System.Platform.numBits = 64) (ctx : Context M) (key : Key)
    (initial : M) (a : Machine) (coins : Measure Tape)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (calibrated : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512)
    (publicFile : World → Slice Std.U8)
    (publicDecoded : ∀ world, decodePublicSetup ((publicFile world).val.map wireByte) =
      some (calibratedSetupRoots ctx key world))
    (verify : World → Slice Std.U8 → Slice Std.U8 → core.result.Result Unit E)
    (coreEq : ∀ world s b l r o (packet : Packet M),
      statement.statement s = .ok (some (Array.make 3#usize [l,r,o])) →
      packet.statement = statementOf l r o →
      ConstructedGoldPbsExternalPacketCodec.decodeFiles initial (s.val.map wireByte) (b.val.map wireByte) = some packet →
      typedProof (b.val.map wireByte) = some (proofFields
        (packet.proof,packet.accumulator,packet.monomial,packet.switching),[]) →
      packet.proof.profileId = (calibratedSetupRoots ctx key world).id →
      packet.proof.protocolVersion = 12 →
      (verify world s b = .Ok () ↔ ConstructedGoldPbsExperiment.Accepted
        (requestContext ctx (calibratedSetupRoots ctx key world) packet) packet.memory world))
    (hasAvx2 : Bool) (partition : Input → List Input)
    (complete : ∀ input, (partition input).flatten = input)
    (sha512Advantage shakeAdvantage budget : ENNReal) :
    let digest := sha512UnixX86Oracle hasAvx2 partition
    let squeeze := HasteBootsSamplerDiagnostic.shake256ReferenceSqueeze
    let verdict := fun (world : World) (bytes : Input) =>
      if fits : bytes.length ≤ Std.Usize.max then
        match observeJoinedRequest (verify world) (requestSlice bytes fits) (oracleProfileWire ctx world) with
        | .ok (some _) => true
        | _ => false
      else false
    let publicBytes := fun world => (publicFile world).val.map wireByte
    let ideal := coins.prod law
    let hybrid := coins.prod (law.map (replaceSha512 digest))
    let deployment := coins.prod (Measure.dirac (concreteHashWorld digest squeeze))
    let bad : Set (Tape × World) := {e | ∃ n,
      let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true ∧ verdict e.2 (s.machine.tapes 0) = true ∧
        calibratedJoinedByteIncorrect key (s.machine.tapes 0)}
    let expectedWork := ∫⁻ e, ⨆ n : Nat,
      ((entrypointCallerState a publicBytes verdict e n).work : ENNReal) ∂ideal
    (∀ e n, let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true → (s.machine.tapes 0).length ≤ Std.Usize.max) →
    hybrid bad ≤ ideal bad + sha512Advantage →
    deployment bad ≤ hybrid bad + shakeAdvantage →
    expectedWork ≤ budget →
    deployment bad ≤ budget / (2 : ENNReal)^128 + (sha512Advantage + shakeAdvantage) := by
  intro digest squeeze verdict publicBytes ideal hybrid deployment bad expectedWork fits
    sha512Comparison shakeComparison workBound
  have idealBound := calibrated_typed_verifier_adaptive_work_128 target ctx key initial a coins
    cache reachable backend calibrated single batch small publicFile publicDecoded verify coreEq fits
  exact calibrated_guarded_verifier_modeled_hash_risk ctx key a coins publicFile verify hasAvx2 partition complete
    sha512Advantage shakeAdvantage budget idealBound sha512Comparison shakeComparison workBound

open Aeneas Aeneas.Std
  ConstructedGoldClassicalStandardEntry ConstructedGoldPbsExternalSetup
  ConstructedGoldPbsExternalVerifier InputIndexedOracle PrivateCoinReplay OracleProgram MeasureTheory in
/-- Transfer guarded, stage-by-stage execution evidence through the
ideal work theorem into the modeled deployment hash world. -/
theorem calibrated_guarded_execution_modeled_hash_risk {M N R E F G : Type}
    (target : System.Platform.numBits = 64) (ctx : Context M) (key : Key)
    (initial : M) (a : Machine) (coins : Measure Tape)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (calibrated : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512)
    (publicFile : World → Slice Std.U8)
    (publicDecoded : ∀ world, decodePublicSetup ((publicFile world).val.map wireByte) =
      some (calibratedSetupRoots ctx key world))
    (verify : World → Slice Std.U8 → Slice Std.U8 → core.result.Result Unit E)
    (execution : CalibratedGuardedExecution (N := N) (R := R) (F := F) (G := G)
      target ctx key initial verify)
    (hasAvx2 : Bool) (partition : Input → List Input)
    (complete : ∀ input, (partition input).flatten = input)
    (sha512Advantage shakeAdvantage budget : ENNReal) :
    let digest := sha512UnixX86Oracle hasAvx2 partition
    let squeeze := HasteBootsSamplerDiagnostic.shake256ReferenceSqueeze
    let verdict := fun (world : World) (bytes : Input) =>
      if fits : bytes.length ≤ Std.Usize.max then
        match observeJoinedRequest (verify world) (requestSlice bytes fits) (oracleProfileWire ctx world) with
        | .ok (some _) => true
        | _ => false
      else false
    let publicBytes := fun world => (publicFile world).val.map wireByte
    let ideal := coins.prod law
    let hybrid := coins.prod (law.map (replaceSha512 digest))
    let deployment := coins.prod (Measure.dirac (concreteHashWorld digest squeeze))
    let bad : Set (Tape × World) := {e | ∃ n,
      let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true ∧ verdict e.2 (s.machine.tapes 0) = true ∧
        calibratedJoinedByteIncorrect key (s.machine.tapes 0)}
    let expectedWork := ∫⁻ e, ⨆ n : Nat,
      ((entrypointCallerState a publicBytes verdict e n).work : ENNReal) ∂ideal
    (∀ e n, let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true → (s.machine.tapes 0).length ≤ Std.Usize.max) →
    hybrid bad ≤ ideal bad + sha512Advantage →
    deployment bad ≤ hybrid bad + shakeAdvantage →
    expectedWork ≤ budget →
    deployment bad ≤ budget / (2 : ENNReal)^128 + (sha512Advantage + shakeAdvantage) := by
  intro digest squeeze verdict publicBytes ideal hybrid deployment bad expectedWork fits
    sha512Comparison shakeComparison workBound
  have idealBound := calibrated_guarded_verifier_adaptive_work_128 target ctx key initial a coins
    cache reachable backend calibrated single batch small publicFile publicDecoded verify execution fits
  exact calibrated_guarded_verifier_modeled_hash_risk ctx key a coins publicFile verify hasAvx2 partition complete
    sha512Advantage shakeAdvantage budget idealBound sha512Comparison shakeComparison workBound

open Aeneas Aeneas.Std
  ConstructedGoldClassicalStandardEntry ConstructedGoldPbsExternalSetup
  ConstructedGoldPbsExternalVerifier InputIndexedOracle PrivateCoinReplay OracleProgram MeasureTheory in
/-- Transcript-keyed single and batch replay supplies the scheduler
observation premises of the guarded deployment bound. -/
theorem calibrated_recorded_execution_modeled_hash_risk {N R E F G : Type}
    (target : System.Platform.numBits = 64) (ctx : Context RecordedOpeningSchedules) (key : Key)
    (initial : RecordedOpeningSchedules) (a : Machine) (coins : Measure Tape)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (calibrated : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ctx.single = recordedOpeningScheduler)
    (batch : ctx.batch = recordedBatchOpeningScheduler)
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512)
    (publicFile : World → Slice Std.U8)
    (publicDecoded : ∀ world, decodePublicSetup ((publicFile world).val.map wireByte) =
      some (calibratedSetupRoots ctx key world))
    (verify : World → Slice Std.U8 → Slice Std.U8 → core.result.Result Unit E)
    (execution : CalibratedGuardedExecution (N := N) (R := R) (F := F) (G := G)
      target ctx key initial verify)
    (hasAvx2 : Bool) (partition : Input → List Input)
    (complete : ∀ input, (partition input).flatten = input)
    (sha512Advantage shakeAdvantage budget : ENNReal) :
    let digest := sha512UnixX86Oracle hasAvx2 partition
    let squeeze := HasteBootsSamplerDiagnostic.shake256ReferenceSqueeze
    let verdict := fun (world : World) (bytes : Input) =>
      if fits : bytes.length ≤ Std.Usize.max then
        match observeJoinedRequest (verify world) (requestSlice bytes fits) (oracleProfileWire ctx world) with
        | .ok (some _) => true
        | _ => false
      else false
    let publicBytes := fun world => (publicFile world).val.map wireByte
    let ideal := coins.prod law
    let hybrid := coins.prod (law.map (replaceSha512 digest))
    let deployment := coins.prod (Measure.dirac (concreteHashWorld digest squeeze))
    let bad : Set (Tape × World) := {e | ∃ n,
      let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true ∧ verdict e.2 (s.machine.tapes 0) = true ∧
        calibratedJoinedByteIncorrect key (s.machine.tapes 0)}
    let expectedWork := ∫⁻ e, ⨆ n : Nat,
      ((entrypointCallerState a publicBytes verdict e n).work : ENNReal) ∂ideal
    (∀ e n, let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true → (s.machine.tapes 0).length ≤ Std.Usize.max) →
    hybrid bad ≤ ideal bad + sha512Advantage →
    deployment bad ≤ hybrid bad + shakeAdvantage →
    expectedWork ≤ budget →
    deployment bad ≤ budget / (2 : ENNReal)^128 + (sha512Advantage + shakeAdvantage) := by
  apply calibrated_guarded_execution_modeled_hash_risk target ctx key initial a coins cache reachable backend
    calibrated _ _ small publicFile publicDecoded verify execution hasAvx2 partition complete
    sha512Advantage shakeAdvantage budget
  · rw [single]
    exact recorded_opening_scheduler_observations
  · rw [batch]
    exact recorded_batch_opening_scheduler_observations


end HasteBootsExtractedStatement
