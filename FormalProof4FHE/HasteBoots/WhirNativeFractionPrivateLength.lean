module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPrivateCut

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPrivateLength
open OracleSpec OracleComp MeasureTheory
open CanonicalCoefficientVector (program cons value)
open CanonicalByteSampler (byteCount)
open CanonicalByteMask (Bytes)
open scoped Classical
noncomputable section

variable {p a b : ℕ} (fuel : ℕ)

open CanonicalByteSampler (runPrefix bits)
open CanonicalByteMask (masked)

/-- Even a rejected candidate remains in the trace. -/
theorem firstWord (r : RejectionSampling.Result (Bytes (byteCount p)))
    (seen : r ∈ support (runPrefix p (fuel + 1))) : 0 < r.2.length := by
  simp only [runPrefix,support_bind,Set.mem_iUnion] at seen
  obtain ⟨x,_,h⟩ := seen
  split at h
  · simp only [support_pure,Set.mem_singleton_iff] at h
    subst r
    exact Nat.zero_lt_succ _
  · simp only [support_map,Set.mem_image] at h
    obtain ⟨_,_,rfl⟩ := h
    exact Nat.zero_lt_succ _

theorem enough (r : CanonicalCoefficientVector.Result p a)
    (seen : r ∈ support (program p (fuel + 1) a)) (ok : r.values ≠ none) :
    a ≤ r.chunks.length := by
  induction a with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [program,support_bind,Set.mem_iUnion] at seen
    obtain ⟨x,hit,tail⟩ := seen
    cases tag : x.1 with
    | none =>
      simp only [tag,support_pure,Set.mem_singleton_iff] at tail
      subst r
      exact (ok rfl).elim
    | some raw =>
      simp only [tag,support_map,Set.mem_image] at tail
      obtain ⟨y,hy,rfl⟩ := tail
      have first := firstWord fuel x hit
      have rest := ih y hy (by simpa [cons] using ok)
      simp only [cons,List.length_append]
      omega

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPrivateLength
