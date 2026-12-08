module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalDeployment
public import FormalProof4FHE.HasteBoots.SharedProofByteCodec
public import FormalProof4FHE.HasteBoots.NativeExactCodec
@[expose] public section

/-! Canonical statement and proof bytes for the external experiment. Worker
memory belongs to the verifier. The joined request concatenates the statement
and proof, which can also be encoded separately for the replay interface. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPacketCodec
open NativePrefixCodec (Codec transport vector)
open NativeGoldPbsSetupWire (statementCodec sourceCodec rootsCodec bitsCodec)
open ConstructedGoldPbsExternalSetup (Packet)
open InputIndexedOracle (Input)

local infixr:60 " ⊗ " => NativePrefixCodec.product

def relationCodec : Codec NativeGoldRelationVerification.Proof :=
  transport (NativeGoldPackedZeroWire.instanceCodec ⊗ NativeGoldPackedZeroWire.firstCodec ⊗
    vector NativeGoldPcsOpening.codec)
    ⟨fun (z,v,o) => ⟨z,v,o⟩, fun p => (p.zero,p.values,p.openings), fun _ => rfl, fun _ => rfl⟩

def radixCodec : Codec NativeGoldRadixProgram.Proof :=
  transport (rootsCodec ⊗ NativeGoldLinearWire.proofCodec ⊗ SharedProofByteCodec.codec)
    ⟨fun (b,l,c) => ⟨b,l,c⟩, fun p => (p.borrowRoots,p.linear,p.comparisons), fun _ => rfl, fun _ => rfl⟩

def monomialCodec : Codec NativeGoldMonomialWire.Proof :=
  transport (rootsCodec ⊗ vector NativeGoldNttRelationWire.proofCodec ⊗ NativeGoldPackedZeroWire.instanceCodec ⊗
    NativeLookupRequestWire.tableCodec ⊗ vector NativeGoldPcsOpening.codec)
    ⟨fun (e,n,p,v,o) => ⟨e,n,p,v,o⟩, fun p => (p.evaluations,p.ntt,p.product,p.values,p.openings),
      fun _ => rfl, fun _ => rfl⟩

def extractionCodec : Codec NativeGoldKeySwitchWire.Extraction :=
  transport (NativeGoldPackedZeroWire.instanceCodec ⊗ NativeGoldPackedZeroWire.rowCodec ⊗ NativeGoldPcsOpening.codec)
    ⟨fun (z,v,o) => ⟨z,v,o⟩, fun p => (p.zero,p.value,p.opening), fun _ => rfl, fun _ => rfl⟩

def switchingCodec : Codec NativeGoldKeySwitchWire.Proof :=
  transport (rootsCodec ⊗ rootsCodec ⊗ NativeByteCodec.digest ⊗ NativeGoldPcsOpening.codec ⊗
    vector NativeGoldNttRelationWire.proofCodec ⊗ relationCodec ⊗ radixCodec ⊗ extractionCodec)
    ⟨fun (c,e,i,o,n,p,d,x) => ⟨c,e,i,o,n,p,d,x⟩,
      fun p => (p.coefficients,p.evaluations,p.input,p.inputOpening,p.ntt,p.product,p.decomposition,p.extraction),
      fun _ => rfl, fun _ => rfl⟩

abbrev Header := NativeGoldClassicalPbsEntry.Proof NativeGoldNttRelationWire.Proof NativeGoldRadixProgram.Proof

/-- The wire puts the Hadamard proof before the transform and radix children. -/
def headerCodec : Codec Header :=
  transport (NativeByteCodec.digest ⊗ bitsCodec ⊗ sourceCodec ⊗ relationCodec ⊗
    vector NativeGoldNttRelationWire.proofCodec ⊗ vector radixCodec)
    ⟨fun (id,v,s,h,n,d) => ⟨id,v,⟨s,n,d,h⟩⟩,
      fun p => (p.profileId,p.protocolVersion,p.payload.sources,p.payload.hadamard,p.payload.ntt,p.payload.decomposition),
      fun _ => rfl, fun _ => rfl⟩

abbrev Proof := Header × NativeGoldAccumulatorWire.Proof × NativeGoldMonomialWire.Proof × NativeGoldKeySwitchWire.Proof

def proofCodec : Codec Proof := headerCodec ⊗ NativeGoldAccumulatorWire.proofCodec ⊗ monomialCodec ⊗ switchingCodec

def requestCodec : Codec (Packet Unit) :=
  transport (statementCodec ⊗ proofCodec)
    ⟨fun (s,h,a,m,k) => ⟨s,h,a,m,k,()⟩,
      fun p => (p.statement,p.proof,p.accumulator,p.monomial,p.switching), fun _ => rfl, fun _ => rfl⟩

def decode {M : Type} (initial : M) (input : Input) : Option (Packet M) :=
  (NativeExactCodec.read requestCodec input).map fun p =>
    ⟨p.statement,p.proof,p.accumulator,p.monomial,p.switching,initial⟩

theorem encode_request (p : Packet Unit) : requestCodec.encode p =
    statementCodec.encode p.statement ++ proofCodec.encode (p.proof,p.accumulator,p.monomial,p.switching) := rfl

theorem decode_iff {M : Type} (initial : M) (input : Input) (p : Packet M) :
    decode initial input = some p ↔
      p.memory = initial ∧ statementCodec.encode p.statement ++
        proofCodec.encode (p.proof,p.accumulator,p.monomial,p.switching) = input := by
  constructor
  · intro h
    obtain ⟨q,parsed,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl,(NativeExactCodec.read_iff requestCodec input q).mp parsed⟩
  · rintro ⟨memory,bytes⟩
    let q : Packet Unit := ⟨p.statement,p.proof,p.accumulator,p.monomial,p.switching,()⟩
    have parsed : NativeExactCodec.read requestCodec input = some q :=
      (NativeExactCodec.read_iff requestCodec input q).mpr bytes
    simp only [decode,parsed,Option.map_some]
    cases p
    simp_all [q]

end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPacketCodec
