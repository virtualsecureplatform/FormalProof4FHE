module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup
open ClassicalGoldRoleBundle (Bundle parameters)
open ConstructedGoldPbsExternalVerifier (Deployment Authenticated response passes)
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExperiment (claimedInput)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open NativeRootMessage (Digest)
open NativePrefixCodec (Vector)
open InputIndexedOracle (Input World)
open OracleProgram (Program run bind)
noncomputable section

/-- Only statement/proof fields and initial worker memory come from a submission. -/
structure Packet (M : Type) where
  statement : NativeGoldPbsSetupWire.Statement
  proof : NativeGoldClassicalPbsEntry.Proof NativeGoldNttRelationWire.Proof NativeGoldRadixProgram.Proof
  accumulator : NativeGoldAccumulatorWire.Proof
  monomial : NativeGoldMonomialWire.Proof
  switching : NativeGoldKeySwitchWire.Proof
  memory : M

structure Roots where
  blind : Fin 16 → Digest
  switching : Fin 13 → Digest
  id : Digest
  blindContext : Digest
  switchingContext : Digest

def rootVector {n : ℕ} (f : Fin n → Digest) (fits : n < 2^64) : Vector Digest :=
  ⟨List.ofFn f,by simpa only [List.length_ofFn] using fits⟩

def publicSetup (r : Roots) : NativeGoldPbsSetupWire.Setup :=
  ⟨⟨1024,728,8,5,1,1⟩,⟨rootVector r.blind (by decide),r.blindContext,1024,728,8⟩,
    ConstructedGoldClassicalStandardEntry.switching r.switchingContext (rootVector r.switching (by decide)) 1⟩

/-- Inputs to classical verification after decoding a request against the
trusted public setup. -/
def requestContext {M : Type} (trusted : Context M) (r : Roots) (packet : Packet M) : Context M :=
  let wire := publicSetup r
  {trusted with
    id := r.id, lutStep := 1, repetitions := 1, binary := wire.br,
    switchingContext := wire.ks.context, switchingRoots := wire.ks.roots, switchingRepetitions := 1,
    statement := packet.statement, proof := packet.proof, accumulatorProof := packet.accumulator,
    monomialProof := packet.monomial, keySwitchProof := packet.switching}

def deploy {M : Type} (trusted : Context M) (key : Key) (decode : Input → Option (Packet M)) (r : Roots) : Deployment M :=
  let wire := publicSetup r
  ⟨NativeByteCodec.digest.encode r.id ++ NativeGoldPbsSetupWire.setupCodec.encode wire,1,key,fun bytes =>
    (decode bytes).map fun packet => (requestContext trusted r packet,packet.memory)⟩

theorem response_of_decoded_packet {M : Type} (trusted : Context M) (key : Key)
    (decode : Input → Option (Packet M)) (roots : Roots) (bytes : Input) (world : World)
    (packet : Packet M) (decoded : decode bytes = some packet) :
    response trusted.bundle (deploy trusted key decode roots) bytes world = true ↔
      ConstructedGoldPbsExperiment.Accepted (requestContext trusted roots packet) packet.memory world := by
  classical
  simp [response, deploy, decoded, passes, requestContext]

/-- These three hashes use the descriptor and context preimages used by the
modeled Rust classical wrapper. All tree roots are computed by separate setup. -/
def setup {M : Type} (trusted : Context M) (key : Key) (decode : Input → Option (Packet M)) : Program (Deployment M) :=
  bind (keyRoots trusted.bundle (nttRoot trusted.runtime.tables) key) fun roots =>
    bind (NativeGoldProfileParent.identifier (NativeGoldProfileConstruction.description trusted.bundle.specification)) fun id =>
      .hash (NativeGoldPbsParameters.contextInput (parameters trusted.bundle .coefficients)) fun br =>
        .hash (NativeGoldPbsParameters.contextInput (parameters trusted.bundle .finalCoefficients)) fun ks =>
          .pure (deploy trusted key decode ⟨roots.1,roots.2,id,br,ks⟩)

set_option maxHeartbeats 2000000 in
theorem authenticated {M : Type} (trusted : Context M) (key : Key) (decode : Input → Option (Packet M))
    (primitive : IsPrimitiveRoot (nttRoot trusted.runtime.tables) (2^(10+1))) :
    Authenticated (setup trusted key decode) := by
  intro world bytes ctx mem
  let psi := nttRoot trusted.runtime.tables
  let out := (run (keyRoots trusted.bundle psi key) world).run
  obtain ⟨blind,switched⟩ := keyRoots_honest trusted.bundle psi key world
  simp only [setup,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
    run,ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,List.append_nil,deploy]
  cases found : decode bytes with
  | none => simp
  | some packet =>
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq]
    rintro ⟨rfl,rfl⟩
    refine ⟨primitive,⟨rfl,rfl,?_⟩,?_⟩
    · intro i
      refine ⟨out.1.2 i,?_,ConstructedGoldPbsSetup.keyCommitment_mono _ psi world out.2 _ ?_ _ _ (switched i)⟩
      · change (List.ofFn out.1.2)[i.val]? = some _
        simp only [List.getElem?_ofFn,i.isLt,↓reduceDIte,Fin.eta]
      · exact List.subset_append_left _ _
    · exact ConstructedGoldPbsForged.blindCommitted_mono _ psi world out.2 _ (List.subset_append_left _ _) _ _ blind

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup
