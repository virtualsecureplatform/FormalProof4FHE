module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAdaptiveRisk
public import FormalProof4FHE.HasteBoots.DecodedEvaluationKey
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsEvaluationSetup
open NativeFields (Goldilocks goldilocksModulus)
open NativeBlindRotation (Cipher)
open ConstructedGoldPbsExternalSetup (Key roots rootProgram deploy Packet)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open ConstructedGoldClassicalStandardEntry (Context)
open ClassicalGoldRoleBundle (Bundle parameters)
open ConstructedGoldPbsSetupExists (grid encodedPayload)
open OracleProgram (Program bind run)
open NativeRootMessage (Digest)
noncomputable section

/-- The public polynomials supplied to preprocessing are already in NTT order. -/
structure EvaluationKey where
  blind : Fin 728 → Bool → Fin 8 → Cipher goldilocksModulus 1024
  switching : Fin 13 → Cipher goldilocksModulus 1024

def coefficients (e : EvaluationKey) (psi : Goldilocks) (h : IsPrimitiveRoot psi 2048) : Key :=
  ⟨fun r side l target => DecodedEvaluationKey.inverse 10 psi h (e.blind r side l target),
   DecodedEvaluationKey.key 10 psi h e.switching⟩

theorem coefficients_eq (e : EvaluationKey) (psi : Goldilocks) (h : IsPrimitiveRoot psi 2048) (k : Key) :
    coefficients e psi h = k ↔
      (∀ r s l t, BlindRotationNTT.transform 10 psi (k.blind r s l t) = e.blind r s l t) ∧
      (∀ l t, BlindRotationNTT.transform 10 psi (k.switching l t) = e.switching l t) := by
  constructor
  · rintro rfl
    exact ⟨fun _ _ _ _ => DecodedEvaluationKey.transform_inverse ..,
      fun _ _ => DecodedEvaluationKey.key_transform ..⟩
  · rintro ⟨br,ks⟩
    have b : (coefficients e psi h).blind = k.blind := by
      funext r s l t
      change DecodedEvaluationKey.inverse 10 psi h _ = _
      rw [← br,DecodedEvaluationKey.inverse_transform]
    have s := DecodedEvaluationKey.key_eq_of_setup 10 psi h e.switching k.switching ks
    cases k
    exact congrArg₂ NativePBS.PublicKey.mk b s

/-- The complete root program uses the supplied evaluation words for both key families. -/
def evaluationRoots (bundle : Bundle) (e : EvaluationKey) : Program ((Fin 16 → Digest) × (Fin 13 → Digest)) :=
  bind (roots 16 fun i =>
    let line := ConstructedGoldPbsBlindSetup.line (fun r => e.blind r (decide (8 ≤ i.val)) ⟨i.val%8,Nat.mod_lt _ (by decide)⟩)
    rootProgram (encodedPayload (parameters bundle .coefficients)
      (ConstructedGoldPbsBlindSetup.column_fits bundle) (grid _ line))) fun blind =>
  bind (roots 13 fun i => rootProgram (encodedPayload (parameters bundle .finalCoefficients)
    (ConstructedGoldPbsSetupExists.column_fits bundle) (grid _ (ConstructedGoldPbsSetupExists.line 1024 (e.switching i))))) fun switching =>
    .pure (blind,switching)

theorem roots_eq (bundle : Bundle) (e : EvaluationKey) (psi : Goldilocks) (h : IsPrimitiveRoot psi 2048) :
    ConstructedGoldPbsExternalSetup.keyRoots bundle psi (coefficients e psi h) = evaluationRoots bundle e := by
  unfold ConstructedGoldPbsExternalSetup.keyRoots
  rw [show ConstructedGoldPbsExternalSetup.blindFamily bundle psi (coefficients e psi h) =
      fun i => ConstructedGoldPbsExternalSetup.blindRoot bundle psi (fun r =>
        (coefficients e psi h).blind r (decide (8 ≤ i.val)) ⟨i.val%8,Nat.mod_lt _ (by decide)⟩) from rfl]
  simp only [
    ConstructedGoldPbsExternalSetup.blindRoot,ConstructedGoldPbsExternalSetup.switchRoot,
    coefficients,DecodedEvaluationKey.transform_inverse,DecodedEvaluationKey.key_transform,evaluationRoots]
  rfl

def setup {M : Type} (ctx : Context M) (e : EvaluationKey) (h : IsPrimitiveRoot (nttRoot ctx.runtime.tables) 2048)
    (decode : InputIndexedOracle.Input → Option (Packet M)) :=
  bind (evaluationRoots ctx.bundle e) fun pair =>
    bind (NativeGoldProfileParent.identifier (NativeGoldProfileConstruction.description ctx.bundle.specification)) fun id =>
      .hash (NativeGoldPbsParameters.contextInput (parameters ctx.bundle .coefficients)) fun br =>
        .hash (NativeGoldPbsParameters.contextInput (parameters ctx.bundle .finalCoefficients)) fun ks =>
          .pure (deploy ctx (coefficients e _ h) decode ⟨pair.1,pair.2,id,br,ks⟩)

theorem setup_eq {M : Type} (ctx : Context M) (e : EvaluationKey) (h : IsPrimitiveRoot (nttRoot ctx.runtime.tables) 2048)
    (decode : InputIndexedOracle.Input → Option (Packet M)) :
    ConstructedGoldPbsExternalSetup.setup ctx (coefficients e _ h) decode = setup ctx e h decode := by
  unfold ConstructedGoldPbsExternalSetup.setup setup
  rw [roots_eq]

open ConstructedGoldPbsExternalVerifier MeasureTheory in
theorem calibrated_adaptive_work_128 {M : Type} (ctx : Context M) (e : EvaluationKey)
    (root : IsPrimitiveRoot (nttRoot ctx.runtime.tables) 2048) (initial : M) (a : Machine)
    (coins : Measure PrivateCoinReplay.Tape)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (profile : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512) :
    let pre := setup ctx e root (ConstructedGoldPbsExternalPacketCodec.decode initial)
    let μ := coins.prod InputIndexedOracle.law
    (2 : ENNReal)^128 * μ {x | ∃ n, badAt ctx.bundle pre a x n} ≤ expectedServiceWork ctx.bundle pre a μ := by
  simpa only [← setup_eq] using ConstructedGoldPbsExternalVerifier.calibrated_adaptive_work_128
    ctx (coefficients e _ root) initial a coins cache reachable backend profile single batch small

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsEvaluationSetup
