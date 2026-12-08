module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalDeployment
public import FormalProof4FHE.HasteBoots.NativeExactCodec
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup
open InputIndexedOracle (Input)
open NativePrefixCodec (product)
open NativeGoldPbsSetupWire (setupCodec)
open NativeRootMessage (Digest)

/-- Recover key-dependent digests from the public setup and check every
remaining field against the deployment used by the lifetime experiment. -/
def decodePublicSetup (bytes : Input) : Option Roots := do
  let (id, s) ← NativeExactCodec.read (product NativeByteCodec.digest setupCodec) bytes
  if hb : s.br.roots.val.length = 16 then
    if hk : s.ks.roots.val.length = 13 then
      let roots : Roots := ⟨fun i => s.br.roots.val[i.val]'(by rw [hb]; exact i.isLt),
        fun i => s.ks.roots.val[i.val]'(by rw [hk]; exact i.isLt), id, s.br.context, s.ks.context⟩
      if publicSetup roots = s then some roots else none
    else none
  else none

def publicSetupBytes (r : Roots) : Input :=
  (product NativeByteCodec.digest setupCodec).encode (r.id,publicSetup r)

theorem decodePublicSetup_sound {bytes : Input} {r : Roots}
    (h : decodePublicSetup bytes = some r) : publicSetupBytes r = bytes := by
  unfold decodePublicSetup at h
  cases parsed : NativeExactCodec.read (product NativeByteCodec.digest setupCodec) bytes with
  | none => simp [parsed] at h
  | some pair =>
    obtain ⟨id,s⟩ := pair
    simp only [parsed,bind,Option.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i same
    cases Option.some.inj h
    unfold publicSetupBytes
    rw [same]
    exact NativeExactCodec.read_sound _ _ _ parsed

theorem decodePublicSetup_complete (r : Roots) :
    decodePublicSetup (publicSetupBytes r) = some r := by
  cases r with
  | mk b k id bc kc =>
    simp [decodePublicSetup,publicSetupBytes,NativeExactCodec.read_encode,publicSetup,rootVector,
      ConstructedGoldClassicalStandardEntry.switching]
    constructor <;> funext i <;> fin_cases i <;> rfl

theorem decodePublicSetup_iff (bytes : Input) (r : Roots) :
    decodePublicSetup bytes = some r ↔ publicSetupBytes r = bytes :=
  ⟨decodePublicSetup_sound, fun h => h ▸ decodePublicSetup_complete r⟩

/-- The provisioned bytes decode to the exact setup and identifier
used by the modeled lifetime experiment. -/
theorem decoded_setup_wire {bytes : Input} {r : Roots}
    (checked : decodePublicSetup bytes = some r) :
    NativeExactCodec.read (product NativeByteCodec.digest setupCodec) bytes =
      some (r.id, publicSetup r) := by
  rw [← decodePublicSetup_sound checked, publicSetupBytes, NativeExactCodec.read_encode]

/-- Any exact wire decode of a checked public setup recovers the same
typed configuration, including the blind-rotation radix exponent. -/
theorem decoded_setup_config {bytes : Input} {r : Roots}
    {id : Digest} {setup : NativeGoldPbsSetupWire.Setup}
    (checked : decodePublicSetup bytes = some r)
    (parsed : NativeExactCodec.read (product NativeByteCodec.digest setupCodec) bytes =
      some (id, setup)) :
    setup.config = ⟨1024, 728, 8, 5, 1, 1⟩ := by
  have same := congrArg Prod.snd (Option.some.inj (parsed.symm.trans (decoded_setup_wire checked)))
  exact congrArg NativeGoldPbsSetupWire.Setup.config same

/-- The checked setup fixes the logical source length and digit count
used by the parent verifier's decomposition and child-count guards. -/
theorem decoded_setup_decomposition {bytes : Input} {r : Roots}
    {id : Digest} {setup : NativeGoldPbsSetupWire.Setup}
    (checked : decodePublicSetup bytes = some r)
    (parsed : NativeExactCodec.read (product NativeByteCodec.digest setupCodec) bytes =
      some (id, setup)) :
    NativeGoldPbsValidation.decomposition setup.config = some (2097152, 8) := by
  rw [decoded_setup_config checked parsed]
  decide +kernel

theorem decode_deployment {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (key : Key) (decode : Input → Option (Packet M)) (r : Roots) :
    decodePublicSetup (deploy ctx key decode r).publicData = some r :=
  decodePublicSetup_complete r

/-- In every modeled oracle world, the recovered root arrays are exactly
the commitments computed by preprocessing the supplied public key. -/
theorem decode_preprocessed_public_data {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (key : Key) (decode : Input → Option (Packet M)) (world : InputIndexedOracle.World) :
    let rootPair := (OracleProgram.run
      (keyRoots ctx.bundle (ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables) key) world).run.1
    let data := (OracleProgram.run (setup ctx key decode) world).run.1.publicData
    ∃ r, decodePublicSetup data = some r ∧ r.blind = rootPair.1 ∧ r.switching = rootPair.2 := by
  dsimp only
  simp only [setup,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
    OracleProgram.run,ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure]
  exact ⟨_,decode_deployment ..,rfl,rfl⟩

end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup
