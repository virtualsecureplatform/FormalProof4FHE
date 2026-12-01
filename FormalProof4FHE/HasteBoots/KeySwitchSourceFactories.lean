module
public import FormalProof4FHE.HasteBoots.PublicSourceGeometry
public import FormalProof4FHE.HasteBoots.ConstructedKeySwitchSourceParameters
public import FormalProof4FHE.HasteBoots.KeySwitchPaddedNTT
public import FormalProof4FHE.HasteBoots.KeySwitchPaddedExtraction
public import FormalProof4FHE.HasteBoots.DecodedKnownInput
public import FormalProof4FHE.HasteBoots.ExecutedHonestProductKey
@[expose] public section

/-! Canonical switching and extraction borrow one retained four-lane decoder.
The native arithmetic constructors fix their caller roots and public tables;
these factories fix only source layouts and correctly typed physical workers. -/
namespace FormalProof4FHE.HasteBoots.KeySwitchSourceFactories
open NativeRootMessage (Digest)
noncomputable section
variable {q c d queries : ℕ} [Fact q.Prime]
  {Cfg Input Response Memory CommitMemory : Type} {H : Cfg → ℕ}
  (source : RecordedPaddedSource.Parameters (ZMod q) Cfg H 4)

/-- A fixed query allocation and one retained decoder serve every original
tail role, independently of its logical arity. -/
def geometry (Index : Type) (logical : ℕ) (fits : logical ≤ source.front+source.suffix)
    (queries : ℕ) : PaddedSourceGeometry.Geometry (ZMod q) Cfg Index H 4 logical where
  parameters := fun _ => source
  queries := fun _ => queries
  fits := fun _ => fits

section Known
variable (enc : MerkleOracle.Encoding Input Digest (List (ZMod q)))
  (fits : 1+c ≤ source.front+source.suffix)
  (raw : Memory → AmbientKnownInput.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    4 (1+c) source.front source.suffix source.degree queries (H source.tag))

def known (memory : Memory) := PublicSourceGeometry.knownInput source enc fits (raw memory)

theorem known_geometry (memory : Memory) : H (known source enc fits raw memory).tag = H source.tag := rfl


theorem known_parameters (memory : Memory) :
    DecodedKnownInput.parameters (c := c) (lanes := 2) (known source enc fits raw memory) H rfl
      source.capacity source.radius = source := AmbientSourceGeometry.parameters source
end Known

section NTT
variable (fits : 1+c ≤ source.front+source.suffix)
  (raw : Fin (d+1) → Memory → PaddedNTT.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory H 4 c 1 4)
  (build : (index : Fin (d+1)) → (memory : Memory) → ((Bool → Digest) × CommitMemory) →
    AuthenticatedNTT.Packet (ZMod q) Memory c 4 1 4 → (side : Bool) →
      NativeBatchVerifier.Protocol (ZMod q) Input Digest Cfg Response Memory 4 source.front source.suffix 4
        source.degree queries (H source.tag))

def ntt (index : Fin (d+1)) (memory : Memory) :=
  PaddedSourceGeometry.ntt (raw index memory) (geometry source Bool (1+c) fits queries) (build index memory)

end NTT

section NTTParameters
variable (fits : 1+c ≤ source.front+source.suffix)
  (raw : Fin (d+1) → Memory → PaddedNTT.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory H 4 c 1 4)
  (build : (index : Fin (d+1)) → (memory : Memory) → ((Bool → Digest) × CommitMemory) →
    AuthenticatedNTT.Packet (ZMod q) Memory c 4 1 4 → (side : Bool) →
      NativeBatchVerifier.Protocol (ZMod q) Input Digest Cfg Response Memory 4 source.front source.suffix 4
        source.degree queries (H source.tag))
  (enc : MerkleOracle.Encoding Input Digest (List (ZMod q))) (family : PackedPBSOriginalReferences.Family d)
  (nodes : 8 ≤ q) (length : 2^c*4 = 2^(c+2)) (psi : ZMod q) (primitive : IsPrimitiveRoot psi (2^(c+3)))

theorem ntt_parameters (index : Fin (d+1)) (memory : Memory) (side : Bool) :
    PaddedStageSourceInterpretation.nttParameters
      (KeySwitchPaddedNTT.factory (ntt source fits raw build) enc family nodes length psi primitive index memory)
      (fun _ => source.capacity) (fun _ => source.radius) side = source := rfl
end NTTParameters

section Reconstruction
variable (fits : 1+c ≤ source.front+source.suffix)
  (raw : Memory → PaddedLinear.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory H (2*d+2) 4 (1+c))
  (build : (memory : Memory) → ((Fin (2*d+2) → Digest) × CommitMemory) →
    PackedLinearOracle.Packet (ZMod q) (Fin (2*d+2)) Memory 4 (1+c) → (factor : Fin (2*d+2)) →
      SingletonOpening.Protocol (ZMod q) Input Digest Cfg Response Memory 4 source.front source.suffix source.degree
        queries (H source.tag))

def reconstruction (memory : Memory) :=
  PaddedSourceGeometry.linear (raw memory) (geometry source (Fin (2*d+2)) (1+c) fits queries) (build memory)

variable
  (enc : MerkleOracle.Encoding Input Digest (List (ZMod q))) (input : NativeGoldParameterStore.Reference)
  (family : PackedPBSOriginalReferences.Family d) (nodes : 8 ≤ q) (radix : ZMod q)

theorem reconstruction_parameters (memory : Memory) (factor : Fin (2*d+2)) :
    PaddedStageSourceInterpretation.linearParameters
      (KeySwitchPaddedReconstruction.stage (reconstruction source fits raw build memory) enc input family nodes radix)
      (fun _ => source.capacity) (fun _ => source.radius) factor = source := rfl
end Reconstruction

section Product
variable (fits : c+1 ≤ source.front+source.suffix)
  (raw : Memory → KeySwitchPaddedProduct.Scheme (q := q) (d := d) (b := 4) (n := c)
    (Input := Input) (Cfg := Cfg) (Response := Response) (Memory := Memory) (CommitMemory := CommitMemory) (heights := H))
  (build : (memory : Memory) → ((PBSHadamard.Factor d → Digest) × CommitMemory) →
    PreparedZeroTerminal.Packet (ZMod q) (PBSHadamard.Factor d) Memory 4 c → (factor : PBSHadamard.Factor d) →
      HeterogeneousSingleOpening.Protocol (ZMod q) Input Digest Cfg Response Memory 4 H
        (fun _ => source.tag) (PaddedSourceGeometry.code (geometry source (PBSHadamard.Factor d) (c+1) fits queries)) factor)

def product (memory : Memory) :=
  PaddedSourceGeometry.zero (raw memory) (geometry source (PBSHadamard.Factor d) (c+1) fits queries) (build memory)

variable
  (enc : MerkleOracle.Encoding Input Digest (List (ZMod q))) (family : PackedPBSOriginalReferences.Family d)
  (firstSmall : 15 ≤ q) (roundSmall : 22 ≤ q) (nodes : 8 ≤ 15)

theorem product_parameters (memory : Memory) (factor : PBSHadamard.Factor d) :
    PaddedStageSourceInterpretation.zeroParameters
      (KeySwitchPaddedProduct.stage (product source fits raw build memory) enc family firstSmall roundSmall nodes)
      (fun _ => source.capacity) (fun _ => source.radius) factor = source := rfl

theorem setup_parameters (memory : Memory) (level : Fin d) :
    ExecutedHonestProductKey.parameters (product source fits raw build memory)
      (fun _ => source.capacity) (fun _ => source.radius) level = source := rfl
end Product

section Extraction
variable (fits : c+1 ≤ source.front+source.suffix)
  (raw : Memory → KeySwitchPaddedExtraction.Scheme (q := q) (c := c) (lanes := 2)
    (Input := Input) (Cfg := Cfg) (Response := Response) (Memory := Memory) (CommitMemory := CommitMemory) (heights := H))
  (build : (memory : Memory) → ((Unit → Digest) × CommitMemory) →
    PreparedPublicZeroTerminal.Packet (ZMod q) Unit Memory 4 c → (factor : Unit) →
      SingletonOpening.Protocol (ZMod q) Input Digest Cfg Response Memory 4 source.front source.suffix source.degree
        queries (H source.tag))

def extraction (memory : Memory) :=
  PublicSourceGeometry.publicZero (raw memory) (geometry source Unit (c+1) fits queries) (build memory)

variable {dimension : ℕ}
  (enc : MerkleOracle.Encoding Input Digest (List (ZMod q))) (family : PackedPBSOriginalReferences.Family d)
  (positive : 0 < dimension)
  (acc : ((Unit → Digest) × CommitMemory) → NativeBlindRotation.Cipher q (2^(c+2)))
  (output : ((Unit → Digest) × CommitMemory) → NativePublic.Ciphertext q dimension)
  (firstSmall : 15 ≤ q) (roundSmall : 22 ≤ q) (nodes : 8 ≤ 15)

theorem extraction_parameters (memory : Memory) (factor : Unit) :
    PaddedStageSourceInterpretation.publicZeroParameters
      (KeySwitchPaddedExtraction.stage (extraction source fits raw build memory) enc family positive acc output firstSmall roundSmall nodes)
      (fun _ => source.capacity) (fun _ => source.radius) factor = source := rfl
end Extraction

end
end FormalProof4FHE.HasteBoots.KeySwitchSourceFactories
