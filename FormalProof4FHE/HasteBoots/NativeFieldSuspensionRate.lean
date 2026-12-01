module

public import FormalProof4FHE.HasteBoots.NativeFieldFuelLimit
public import FormalProof4FHE.HasteBoots.ClosedByteMachineBabyBearFieldWork

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeFieldSuspensionRate

open OracleSpec OracleComp ProbabilityTheory MeasureTheory
open NativeFields (babyBearModulus goldilocksModulus)
open NativeBrakedownCalibration (Role)

theorem reject_eq (p : ℕ) (valid : 1 < p) :
    RejectionSampling.reject (CanonicalByteSampler.accepted p) =
      1 - (p : ENNReal) / (2 ^ CanonicalByteSampler.bits p : ℕ) := by
  have hit : RejectionSampling.hit (CanonicalByteSampler.accepted p) (fun _ => True) =
      (p : ENNReal) / (2 ^ CanonicalByteSampler.bits p : ℕ) := by
    simpa only [Finset.filter_true, Finset.card_univ, Fintype.card_fin] using
      CanonicalByteSampler.hit_fraction p valid (fun _ => True)
  rw [← hit, ← RejectionSampling.one_sub_reject]
  exact (ENNReal.sub_sub_cancel (by simp) (prEvent_le_one _)).symm

/-- The native masked candidate rejects with probability at most one in
sixteen for both fields used by protocol 12. -/
theorem reject_le (p : ℕ) (field : p = babyBearModulus ∨ p = goldilocksModulus) :
    RejectionSampling.reject (CanonicalByteSampler.accepted p) ≤ 1 / (16 : ENNReal) := by
  have valid : 1 < p := by rcases field with rfl | rfl <;> decide +kernel
  rw [reject_eq p valid]
  have fraction (value den : ℕ) (nonzero : den ≠ 0)
      (number : (1 : NNReal) ≤ 1 / 16 + (value : NNReal) / den) :
      (1 : ENNReal) - (value : ENNReal) / den ≤ 1 / 16 := by
    apply tsub_le_iff_right.mpr
    have denNN : (den : NNReal) ≠ 0 := by exact_mod_cast nonzero
    simpa only [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_ofNat, ENNReal.coe_natCast,
      ENNReal.coe_div (by norm_num : (16 : NNReal) ≠ 0), ENNReal.coe_div denNN] using
      (ENNReal.coe_le_coe.mpr number)
  rcases field with rfl | rfl
  · have bits : CanonicalByteSampler.bits babyBearModulus = 31 := by decide +kernel
    rw [bits]
    apply fraction _ _ (by decide)
    apply NNReal.coe_le_coe.mp
    push_cast
    norm_num [babyBearModulus]
  · have bits : CanonicalByteSampler.bits goldilocksModulus = 64 := by decide +kernel
    rw [bits]
    apply fraction _ _ (by decide)
    apply NNReal.coe_le_coe.mp
    push_cast
    norm_num [goldilocksModulus]

/-- All four calibrated BabyBear Brakedown openings request at most 36864
prime coefficients in a single field phase. -/
theorem babyBear_opening_count_le (role : Role) :
    (ClosedByteMachineBabyBearFieldWork.roleGeometry role).randomCount.val ≤ 36864 := by
  cases role <;> decide +kernel

private theorem uniformOn_eq_sample {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [SampleableType A] (event : A → Prop) :
    uniformOn (Set.univ : Set A) {a | event a} = Pr{let a ← $ᵗ A}[event a] := by
  classical
  let selected := Finset.univ.filter event
  have represented : (selected : Set A) = {a | event a} := by ext; simp [selected]
  rw [← represented, ← Finset.coe_univ, uniformOn_apply_finset, Finset.univ_inter,
    SampleableType.prEvent_uniformSample, Finset.card_univ]

/-- Bound shortage by a union over the subsets of positions whose candidates
reject. Each specified subset has a product probability. -/
theorem suspensionRisk_le (p fuel count minimum : ℕ) (enough : minimum + count ≤ fuel) :
    NativeFieldFuelLimit.suspensionRisk p fuel count ≤
      (2 : ENNReal)^fuel * RejectionSampling.reject (CanonicalByteSampler.accepted p)^minimum := by
  classical
  let rejectSet : Set (CanonicalByteMask.Bytes (CanonicalByteSampler.byteCount p)) :=
    {raw | raw ∉ CanonicalByteSampler.accepted p}
  let event (raw : Fin fuel → CanonicalByteMask.Bytes (CanonicalByteSampler.byteCount p)) : Prop :=
    ((List.ofFn fun i => List.ofFn (raw i)).filter
      (fun bytes => decide (CanonicalTranscriptSampler.candidate p bytes < p))).length < count
  have curry :
      NativeFieldFuelLimit.suspensionRisk p fuel count =
        uniformOn Set.univ {raw | event raw} := by
    unfold NativeFieldFuelLimit.suspensionRisk
    rw [uniformOn_eq_sample, uniformOn_eq_sample]
    exact SampleableType.prEvent_uniformSample_equiv (Equiv.curry _ _ _) event
  let hit (positions : Finset (Fin fuel)) :
      Set (Fin fuel → CanonicalByteMask.Bytes (CanonicalByteSampler.byteCount p)) :=
    if minimum ≤ positions.card then (positions : Set (Fin fuel)).pi (fun _ => rejectSet) else ∅
  have cover : {raw | event raw} ⊆ ⋃ positions, hit positions := by
    intro raw shortage
    let bad := (List.finRange fuel).filter (fun i => decide (raw i ∈ rejectSet))
    have card : bad.toFinset.card = bad.length :=
      List.toFinset_card_of_nodup ((List.nodup_finRange fuel).filter _)
    have lengths := List.length_eq_length_filter_add
      (l := List.finRange fuel) (fun i => decide (raw i ∈ rejectSet))
    have goodLength :
        ((List.finRange fuel).filter (fun i => !decide (raw i ∈ rejectSet))).length < count := by
      change event raw at shortage
      unfold event at shortage
      rw [List.ofFn_eq_map, List.filter_map, List.length_map] at shortage
      simpa [Function.comp_def, rejectSet, CanonicalByteSampler.accepted,
        CanonicalTranscriptSampler.candidate_ofFn, ← decide_not, not_le] using shortage
    have size : minimum ≤ bad.toFinset.card := by
      rw [card]
      simp only [List.length_finRange] at lengths
      change minimum ≤ ((List.finRange fuel).filter (fun i => decide (raw i ∈ rejectSet))).length
      omega
    refine Set.mem_iUnion.mpr ⟨bad.toFinset, ?_⟩
    simp only [hit, size, ite_true, Set.mem_pi, Finset.mem_coe, List.mem_toFinset, bad, List.mem_filter]
    intro i member
    exact of_decide_eq_true member.2
  rw [curry]
  let μ := uniformOn (Set.univ : Set (CanonicalByteMask.Bytes (CanonicalByteSampler.byteCount p)))
  have piLaw : uniformOn (Set.univ : Set (Fin fuel → CanonicalByteMask.Bytes (CanonicalByteSampler.byteCount p))) =
      Measure.pi (fun _ : Fin fuel => μ) := by
    simpa only [Set.pi_univ] using
      (uniformOn_pi (f := fun _ : Fin fuel => (Set.univ : Set (CanonicalByteMask.Bytes (CanonicalByteSampler.byteCount p)))))
  rw [piLaw]
  have per (positions : Finset (Fin fuel)) :
      (Measure.pi (fun _ : Fin fuel => μ)) (hit positions) ≤
        RejectionSampling.reject (CanonicalByteSampler.accepted p)^minimum := by
    unfold hit
    split
    · rename_i size
      rw [Measure.pi_pi_finset]
      have scalar : μ rejectSet = RejectionSampling.reject (CanonicalByteSampler.accepted p) :=
        uniformOn_eq_sample (fun raw => raw ∉ CanonicalByteSampler.accepted p)
      rw [Finset.prod_const, scalar]
      exact pow_le_pow_of_le_one (by positivity) (prEvent_le_one _) size
    · simp
  refine ((measure_mono cover).trans (measure_iUnion_le _)).trans ((ENNReal.tsum_le_tsum per).trans ?_)
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, le_refl]

/-- A window of 65536 candidates suffices for the calibrated opening
coefficient counts with a fixed-key suspension allowance of 2⁻²⁵⁶. -/
theorem calibrated_suspensionRisk_le (p count : ℕ) (field : p = babyBearModulus ∨ p = goldilocksModulus)
    (countBound : count ≤ 36864) :
    NativeFieldFuelLimit.suspensionRisk p (2 ^ 16) count ≤ 1 / (2 : ENNReal)^256 := by
  have enough : 16448 + count ≤ 2 ^ 16 := by omega
  apply (suspensionRisk_le p (2 ^ 16) count 16448 enough).trans
  apply (mul_le_mul' le_rfl (pow_le_pow_left' (reject_le p field) 16448)).trans
  have rate : (1 / (16 : ENNReal)) ^ 16448 = ((2 : ENNReal) ^ (2 ^ 16) * 2 ^ 256)⁻¹ := by
    rw [one_div, ← ENNReal.inv_pow, show (16 : ENNReal) = 2^4 by norm_num, ← pow_mul,
      show 4 * 16448 = (2 : ℕ)^16 + 256 by decide, pow_add]
  rw [rate, ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul, one_div]

/-- Apply the calibrated tail to all adaptive first reads in one execution. -/
theorem calibrated_firstRead_le {A : Type} (program : OracleProgram.Program A) (p count : ℕ)
    (field : p = babyBearModulus ∨ p = goldilocksModulus) (countBound : count ≤ 36864) :
    InputIndexedOracle.law (⋃ position, NativeFieldFuelLimit.FirstReadSuspension program p (2 ^ 16) count position) ≤
      ∫⁻ world, ((OracleProgram.run program world).run.2.length : ENNReal) *
        (1 / (2 : ENNReal)^256) ∂InputIndexedOracle.law := by
  apply (NativeFieldFuelLimit.firstReadSuspension_le program p (2 ^ 16) count).trans
  exact lintegral_mono (fun _ => mul_le_mul' le_rfl (calibrated_suspensionRisk_le p count field countBound))

end FormalProof4FHE.HasteBoots.NativeFieldSuspensionRate
