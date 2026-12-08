module
public import FormalProof4FHE.HasteBoots.FixedDecoderObstruction
public import FormalProof4FHE.HasteBoots.NativeFields
@[expose] public section

/-! An obstruction to a small generic fixed-decoder column bound at the
native source geometry. This is a semantic block-RS/uniform-column result.
It supplies neither a native oracle execution nor a false PBS application. -/
namespace FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction
open NativeFields (Goldilocks)
open ProbabilityTheory
noncomputable section

def code (domain : Fin 512 ↪ Goldilocks) := BlockCode.code domain 256 4

theorem distance (domain : Fin 512 ↪ Goldilocks) :
    Code.minDist (code domain : Set (Fin 512 → Fin 4 → Goldilocks)) = 257 := by
  simpa only [code,Fintype.card_fin] using BlockCode.minDist domain 256 4 (by decide +kernel)

/-- The fixed-codeword rates for both native roles follow from whole-symbol
minimum distance when the sampled row itself is a codeword. -/
theorem fixed_codeword_probability {n m width : ℕ} [NeZero n] [NeZero width]
    (domain : Fin n ↪ Goldilocks) (positive : 0 < m)
    (fits : m ≤ n) (raw claimed : Fin n → Fin width → Goldilocks)
    (leftC : raw ∈ BlockCode.code domain m width)
    (rightC : claimed ∈ BlockCode.code domain m width) (different : raw ≠ claimed)
    [SampleableType (Fin 128 → Fin n)] :
    Pr{let draw ← $ᵗ (Fin 128 → Fin n)}[ColumnOpening.Agrees raw claimed draw] ≤
      (((m - 1 : ℕ) : ENNReal) / n)^128 := by
  classical
  let C : Set (Fin n → Fin width → Goldilocks) := BlockCode.code domain m width
  have lower := Code.minDist_le_dist (C := C) leftC rightC different
  have bound := ColumnOpening.probability_le raw claimed 128 (Code.minDist C) lower
  have dist : Code.minDist C = n - m + 1 := by
    simpa [C] using BlockCode.minDist domain m width positive
  simpa only [Fintype.card_fin, dist, show n - (n - m + 1) = m - 1 by omega] using bound

/-- With denominator 1024^128 the two fixed-codeword column rates have
numerators 510^128 and 511^128. Two units of work cover their union
bound at 128 bits, while one unit does not. -/
theorem fixed_codeword_two_role_budget :
    1024^128 < (510^128 + 511^128) * (2:Nat)^128 ∧
    (510^128 + 511^128) * (2:Nat)^128 ≤ 2 * 1024^128 := by
  decide +kernel

def rate : NNReal := (383/512)^128

theorem rate_gt_nnreal : (1 : NNReal)/2^64 < rate := by
  norm_num [rate]

theorem rate_gt : (1 : ENNReal)/2^64 < (rate : ENNReal) := by
  have strict := ENNReal.coe_lt_coe.mpr rate_gt_nnreal
  norm_num only [ENNReal.coe_div,ENNReal.coe_one,ENNReal.coe_pow,ENNReal.coe_ofNat,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,pow_ne_zero] at strict
  norm_num at strict ⊢
  exact strict

/-- Both distances are whole-symbol column distances for the actual four-symbol
block code, rather than for a two-codeword or binary surrogate. -/
theorem words (domain : Fin 512 ↪ Goldilocks) :
    ∃ raw claimed : Fin 512 → Fin 4 → Goldilocks, claimed ∈ code domain ∧ claimed ≠ 0 ∧
      hammingDist raw 0 = 128 ∧ hammingDist raw claimed = 129 ∧
      (¬∃ source ∈ code domain, hammingDist raw source ≤ 85) := by
  have result := FixedDecoderObstruction.masked_word (code domain) 128 85
    (by decide +kernel) (by rw [distance]; decide +kernel)
  simpa only [distance] using result

theorem shared_probability {Test : Type} (raw claimed : Fin 512 → Fin 4 → Goldilocks)
    (scalars : Test → Goldilocks) (apart : hammingDist raw claimed = 129)
    [SampleableType (Fin 128 → Fin 512)] :
    Pr{let draw ← $ᵗ (Fin 128 → Fin 512)}[
      ColumnOpening.Agrees raw claimed draw ∧
      ∀ test, ColumnOpening.Agrees (scalars test • raw) (scalars test • claimed) draw] =
        (rate : ENNReal) := by
  rw [FixedDecoderObstruction.shared_probability raw claimed scalars 128,apart]
  simp only [Fintype.card_fin]
  norm_num only [Nat.reduceSub]
  simp only [rate,ENNReal.coe_pow,ENNReal.coe_div (by norm_num : (512 : NNReal) ≠ 0),
    ENNReal.coe_ofNat]

/-- A repeated-row matrix has zero decoded source, while a nonzero coded
response and all its scalar checks survive with probability above 2^-64.
All checks here share one uniform vector of exactly 128 ordered columns. -/
theorem obstruction (domain : Fin 512 ↪ Goldilocks) {Test : Type}
    (scalars : Test → Goldilocks) [SampleableType (Fin 128 → Fin 512)] :
    ∃ raw claimed : Fin 512 → Fin 4 → Goldilocks, claimed ∈ code domain ∧ claimed ≠ 0 ∧
      CommonSource.decode (code domain : Set (Fin 512 → Fin 4 → Goldilocks)) 85
        (fun position (_ : Fin 512 × Fin 4) => raw position) = 0 ∧
      Pr{let draw ← $ᵗ (Fin 128 → Fin 512)}[
        ColumnOpening.Agrees raw claimed draw ∧
        ∀ test, ColumnOpening.Agrees (scalars test • raw) (scalars test • claimed) draw] = (rate : ENNReal) := by
  obtain ⟨raw,claimed,coded,nonzero,_,apart,far⟩ := words domain
  exact ⟨raw,claimed,coded,nonzero,
    FixedDecoderObstruction.decode_repeated_zero (code domain) raw 85 far,
    shared_probability raw claimed scalars apart⟩

/-- Consequently a uniform 2^-64 bound on this generic fixed-decoder event
is false. This does not negate a bound on actual false application outputs. -/
theorem no_small_bound (domain : Fin 512 ↪ Goldilocks) {Test : Type}
    (scalars : Test → Goldilocks) [SampleableType (Fin 128 → Fin 512)] :
    ¬∀ raw claimed : Fin 512 → Fin 4 → Goldilocks, claimed ∈ code domain → claimed ≠ 0 →
      CommonSource.decode (code domain : Set (Fin 512 → Fin 4 → Goldilocks)) 85
        (fun position (_ : Fin 512 × Fin 4) => raw position) = 0 →
      Pr{let draw ← $ᵗ (Fin 128 → Fin 512)}[
        ColumnOpening.Agrees raw claimed draw ∧
        ∀ test, ColumnOpening.Agrees (scalars test • raw) (scalars test • claimed) draw] ≤
          (1 : ENNReal)/2^64 := by
  intro upper
  obtain ⟨raw,claimed,coded,nonzero,decoded,probability⟩ := obstruction domain scalars
  have bound := upper raw claimed coded nonzero decoded
  rw [probability] at bound
  exact (not_le_of_gt rate_gt) bound

end
end FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction
