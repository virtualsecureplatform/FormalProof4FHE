module
public import FormalProof4FHE.HasteBoots.PaddedSourceGeometry
public import FormalProof4FHE.HasteBoots.AmbientSourceGeometry
public import FormalProof4FHE.HasteBoots.AmbientKnownInput
@[expose] public section

/-! Trusted retained-source layouts for public-table checks. The known-input
and extraction workers keep the raw logical callbacks and commitment work. -/
namespace FormalProof4FHE.HasteBoots.PublicSourceGeometry
noncomputable section
variable {F Cfg Input Digest Response Memory CommitMemory Private Public Term FirstMessage Message : Type}
  [Field F] {H : Cfg → ℕ} {b n queries : ℕ}

def knownInput (source : RecordedPaddedSource.Parameters F Cfg H b)
    (enc : MerkleOracle.Encoding Input Digest (List F))
    (fits : n ≤ source.front+source.suffix)
    (raw : AmbientKnownInput.Scheme F Input Digest Cfg Response Memory CommitMemory
      b n source.front source.suffix source.degree queries (H source.tag)) :=
  {raw with
    padding := source.front+source.suffix-n
    dimensions := Nat.sub_add_cancel fits
    encoding := enc
    domain := source.domain
    tag := source.tag}

theorem known_parameters (source : RecordedPaddedSource.Parameters F Cfg H b)
    (enc : MerkleOracle.Encoding Input Digest (List F)) (fits : n ≤ source.front+source.suffix)
    (raw : AmbientKnownInput.Scheme F Input Digest Cfg Response Memory CommitMemory
      b n source.front source.suffix source.degree queries (H source.tag)) :
    AmbientSourceDescriptor.parameters (front := source.front) H (knownInput source enc fits raw).tag rfl
      (knownInput source enc fits raw).domain source.capacity source.radius = source :=
  AmbientSourceGeometry.parameters source

theorem known_commit (source : RecordedPaddedSource.Parameters F Cfg H b)
    (enc : MerkleOracle.Encoding Input Digest (List F)) (fits : n ≤ source.front+source.suffix)
    (raw : AmbientKnownInput.Scheme F Input Digest Cfg Response Memory CommitMemory
      b n source.front source.suffix source.degree queries (H source.tag)) :
    (knownInput source enc fits raw).commit = raw.commit := rfl

def publicZero
    (raw : PaddedPublicZeroCheck.Scheme F Private Public Term FirstMessage Message Input Digest Cfg Response Memory CommitMemory H b n)
    (g : PaddedSourceGeometry.Geometry F Cfg Private H b (n+1))
    (build : ((Private → Digest) × CommitMemory) → PreparedPublicZeroTerminal.Packet F Private Memory b n → (factor : Private) →
      SingletonOpening.Protocol F Input Digest Cfg Response Memory b
        (g.parameters factor).front (g.parameters factor).suffix (g.parameters factor).degree
        (g.queries factor) (H (g.parameters factor).tag)) :=
  {raw with
    tag := fun factor => (g.parameters factor).tag
    code := PaddedSourceGeometry.code g
    padding := PaddedSourceGeometry.padding g
    dimensions := PaddedSourceGeometry.dimensions g
    domain := fun factor => (g.parameters factor).domain
    build := build}

theorem public_zero_parameters
    (raw : PaddedPublicZeroCheck.Scheme F Private Public Term FirstMessage Message Input Digest Cfg Response Memory CommitMemory H b n)
    (g : PaddedSourceGeometry.Geometry F Cfg Private H b (n+1))
    (build : ((Private → Digest) × CommitMemory) → PreparedPublicZeroTerminal.Packet F Private Memory b n → (factor : Private) →
      SingletonOpening.Protocol F Input Digest Cfg Response Memory b
        (g.parameters factor).front (g.parameters factor).suffix (g.parameters factor).degree
        (g.queries factor) (H (g.parameters factor).tag)) (factor : Private) :
    PaddedStageSourceInterpretation.publicZeroParameters (publicZero raw g build)
      (fun factor => (g.parameters factor).capacity) (fun factor => (g.parameters factor).radius) factor = g.parameters factor := rfl

theorem public_zero_commit
    (raw : PaddedPublicZeroCheck.Scheme F Private Public Term FirstMessage Message Input Digest Cfg Response Memory CommitMemory H b n)
    (g : PaddedSourceGeometry.Geometry F Cfg Private H b (n+1))
    (build : ((Private → Digest) × CommitMemory) → PreparedPublicZeroTerminal.Packet F Private Memory b n → (factor : Private) →
      SingletonOpening.Protocol F Input Digest Cfg Response Memory b
        (g.parameters factor).front (g.parameters factor).suffix (g.parameters factor).degree
        (g.queries factor) (H (g.parameters factor).tag)) :
    (publicZero raw g build).commit = raw.commit := rfl

end
end FormalProof4FHE.HasteBoots.PublicSourceGeometry
