module
public import FormalProof4FHE.HasteBoots.AmbientSourceGeometry
@[expose] public section

/-! Native interpolation and retained source binding preserve each other's
trusted fields. These identities concern the actual verifier constructors. -/
namespace FormalProof4FHE.HasteBoots.NativeBlindSourceGeometry
noncomputable section
variable {F Cfg Input Digest Response Memory CommitMemory Factor Term : Type}
  [Field F] {H : Cfg → ℕ} {b n queries characteristic productDegree : ℕ}
  [CharP F characteristic]
  (source : RecordedPaddedSource.Parameters F Cfg H b)
  (enc : MerkleOracle.Encoding Input Digest (List F))
  (firstSmall : (2*b-1)*productDegree+1 ≤ characteristic)
  (roundSmall : (2*b-1)*(productDegree+1)+1 ≤ characteristic)
  (nodesEnough : 2*b ≤ (2*b-1)*productDegree+1)
  (raw : AuthenticatedZeroCheck.Scheme F Factor Term
    (Fin b → Fin ((2*b-1)*productDegree+1) → F) (Fin ((2*b-1)*(productDegree+1)+1) → F)
    Input Digest Cfg Response Memory CommitMemory b n source.front source.suffix source.degree queries (H source.tag))

/-- Source binding and native interpolation commute without changing any
private callback, sampler or verifier continuation. -/
theorem zero_native :
    AmbientSourceGeometry.zero source enc
      (AuthenticatedZeroCheck.nativeScheme characteristic productDegree firstSmall roundSmall nodesEnough raw) =
    AuthenticatedZeroCheck.nativeScheme characteristic productDegree firstSmall roundSmall nodesEnough
      (AmbientSourceGeometry.zero source enc raw) := rfl

end
end FormalProof4FHE.HasteBoots.NativeBlindSourceGeometry
