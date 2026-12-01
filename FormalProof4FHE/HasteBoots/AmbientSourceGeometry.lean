module
public import FormalProof4FHE.HasteBoots.AmbientSourceDescriptor
public import FormalProof4FHE.HasteBoots.AuthenticatedNTT
public import FormalProof4FHE.HasteBoots.AuthenticatedLinear
public import FormalProof4FHE.HasteBoots.AuthenticatedZeroCheck
public import FormalProof4FHE.HasteBoots.AuthenticatedPublicZeroCheck
public import FormalProof4FHE.HasteBoots.AmbientAccumulator
@[expose] public section

/-! Install a retained public source descriptor in the unpadded verifier
factories. Every original source uses the supplied native allocation, domain
and decoder radius. The original commitment computations remain unchanged. -/
namespace FormalProof4FHE.HasteBoots.AmbientSourceGeometry
noncomputable section
variable {F Cfg Input Digest Response Memory CommitMemory Factor Term FirstMessage Message Private Public : Type}
  [Field F] {H : Cfg → ℕ} {b c r k n count queries : ℕ}
  (p : RecordedPaddedSource.Parameters F Cfg H b)
  (enc : MerkleOracle.Encoding Input Digest (List F))

/-- A fixed ambient descriptor recovers the retained public record exactly. -/
theorem parameters :
    AmbientSourceDescriptor.parameters (front := p.front) H p.tag rfl p.domain p.capacity p.radius = p := by
  cases p
  rfl

/-- Use the original allocated source object for both sides of the NTT. -/
def ntt (raw : AuthenticatedNTT.Scheme F Input Digest Cfg Response Memory CommitMemory
    b c r k p.front p.suffix p.degree queries (H p.tag)) :=
  {raw with encoding := enc,tag := fun _ => p.tag,domain := p.domain}

/-- Every reconstructed input, digit and borrow uses the retained source code. -/
def linear (raw : AuthenticatedLinear.Scheme F Input Digest Cfg Response Memory CommitMemory
    count b p.front p.suffix p.degree queries (H p.tag)) :=
  {raw with encoding := enc,tag := fun _ => p.tag,domain := p.domain}

/-- Fix private product source metadata before any challenge is sampled. -/
def zero (raw : AuthenticatedZeroCheck.Scheme F Factor Term FirstMessage Message Input Digest Cfg Response Memory CommitMemory
    b n p.front p.suffix p.degree queries (H p.tag)) :=
  {raw with encoding := enc,tag := fun _ => p.tag,domain := p.domain}

/-- Accumulator context binding later preserves these trusted source fields. -/
def accumulator (raw : AmbientAccumulator.Scheme F Input Digest Cfg Response Memory CommitMemory
    b c r p.front p.suffix p.degree queries (H p.tag)) :=
  {raw with encoding := enc,tag := fun _ => p.tag,domain := p.domain}

/-- Public product tables remain those of the raw logical scheme. -/
def publicZero (raw : AuthenticatedPublicZeroCheck.Scheme F Private Public Term FirstMessage Message Input Digest Cfg Response Memory CommitMemory
    b n p.front p.suffix p.degree queries (H p.tag)) :=
  {raw with encoding := enc,tag := fun _ => p.tag,domain := p.domain}

theorem ntt_parameters
    (raw : AuthenticatedNTT.Scheme F Input Digest Cfg Response Memory CommitMemory
      b c r k p.front p.suffix p.degree queries (H p.tag)) (side : Bool) :
    AmbientSourceDescriptor.parameters (front := p.front) H ((ntt p enc raw).tag side) rfl
      (ntt p enc raw).domain p.capacity p.radius = p := parameters p

theorem linear_parameters
    (raw : AuthenticatedLinear.Scheme F Input Digest Cfg Response Memory CommitMemory
      count b p.front p.suffix p.degree queries (H p.tag)) (factor : Fin count) :
    AmbientSourceDescriptor.parameters (front := p.front) H ((linear p enc raw).tag factor) rfl
      (linear p enc raw).domain p.capacity p.radius = p := parameters p

theorem zero_parameters
    (raw : AuthenticatedZeroCheck.Scheme F Factor Term FirstMessage Message Input Digest Cfg Response Memory CommitMemory
      b n p.front p.suffix p.degree queries (H p.tag)) (factor : Factor) :
    AmbientSourceDescriptor.parameters (front := p.front) H ((zero p enc raw).tag factor) rfl
      (zero p enc raw).domain p.capacity p.radius = p := parameters p

theorem accumulator_parameters
    (raw : AmbientAccumulator.Scheme F Input Digest Cfg Response Memory CommitMemory
      b c r p.front p.suffix p.degree queries (H p.tag)) (factor : Fin 7) :
    AmbientSourceDescriptor.parameters (front := p.front) H ((accumulator p enc raw).tag factor) rfl
      (accumulator p enc raw).domain p.capacity p.radius = p := parameters p

theorem publicZero_parameters
    (raw : AuthenticatedPublicZeroCheck.Scheme F Private Public Term FirstMessage Message Input Digest Cfg Response Memory CommitMemory
      b n p.front p.suffix p.degree queries (H p.tag)) (factor : Private) :
    AmbientSourceDescriptor.parameters (front := p.front) H ((publicZero p enc raw).tag factor) rfl
      (publicZero p enc raw).domain p.capacity p.radius = p := parameters p

theorem ntt_commit
    (raw : AuthenticatedNTT.Scheme F Input Digest Cfg Response Memory CommitMemory
      b c r k p.front p.suffix p.degree queries (H p.tag)) :
    (ntt p enc raw).commit = raw.commit := rfl

theorem linear_commit
    (raw : AuthenticatedLinear.Scheme F Input Digest Cfg Response Memory CommitMemory
      count b p.front p.suffix p.degree queries (H p.tag)) :
    (linear p enc raw).commit = raw.commit := rfl

theorem zero_commit
    (raw : AuthenticatedZeroCheck.Scheme F Factor Term FirstMessage Message Input Digest Cfg Response Memory CommitMemory
      b n p.front p.suffix p.degree queries (H p.tag)) :
    (zero p enc raw).commit = raw.commit := rfl

theorem accumulator_commit
    (raw : AmbientAccumulator.Scheme F Input Digest Cfg Response Memory CommitMemory
      b c r p.front p.suffix p.degree queries (H p.tag)) :
    (accumulator p enc raw).commit = raw.commit := rfl

theorem publicZero_commit
    (raw : AuthenticatedPublicZeroCheck.Scheme F Private Public Term FirstMessage Message Input Digest Cfg Response Memory CommitMemory
      b n p.front p.suffix p.degree queries (H p.tag)) :
    (publicZero p enc raw).commit = raw.commit := rfl

end
end FormalProof4FHE.HasteBoots.AmbientSourceGeometry
