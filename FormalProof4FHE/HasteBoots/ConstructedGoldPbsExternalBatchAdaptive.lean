module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalBatchBudget
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

def fundedBatchFailure (quota : ℕ) (role : Fin 4) (dummy : Digest) : Set (Tape × World) :=
  ⋃ n, ⋃ k, fundedRead ctx key decode a quota role n k ∩ {e | batchAt ctx key decode a e n k role dummy}

/-- The actual work on the tick pays for the first eligible reads, wherever
they occur in the execution. Both the work and the read depths are random. -/
theorem funded_batch_lifetime (coins : Measure Tape) (quota : ℕ) (role : Fin 4) (dummy : Digest) :
    let μ := coins.prod law
    μ (fundedBatchFailure ctx key decode a quota role dummy) ≤
      ((1/(2 : ENNReal)^164 + 1/2^141) * quota) * expectedServiceWork ctx.bundle (setup ctx key decode) a μ := by
  intro μ
  let gate := fundedRead ctx key decode a quota role
  let rate : ENNReal := 1/2^164+1/2^141
  have hm := fundedRead_measurable ctx key decode a quota role
  have gate_mass (n k : ℕ) : μ (gate n k) = ∫⁻ e, (gate n k).indicator (fun _ => (1 : ENNReal)) e ∂μ := by
    rw [lintegral_indicator_const (hm n k),one_mul]
  have mass (n : ℕ) : (∑' k, μ (gate n k)) ≤ quota * ∫⁻ e, (paidWork ctx key decode a n e : ENNReal) ∂μ := by
    simp_rw [gate_mass]
    rw [←lintegral_tsum (fun k => (measurable_const.indicator (hm n k)).aemeasurable),
      ←lintegral_const_mul' _ _ (by finiteness)]
    exact lintegral_mono (fun e => (fundedRead_count ctx key decode a quota role n e).trans_eq (Nat.cast_mul _ _))
  unfold fundedBatchFailure
  apply (measure_iUnion_le _).trans
  have tick (n : ℕ) : μ (⋃ k, gate n k ∩ {e | batchAt ctx key decode a e n k role dummy}) ≤
      (rate * quota) * ∫⁻ e, (paidWork ctx key decode a n e : ENNReal) ∂μ := by
    apply (measure_iUnion_le _).trans
    apply (ENNReal.tsum_le_tsum (fun k => funded_batch_probability ctx key decode a coins quota role n k dummy)).trans
    rw [ENNReal.tsum_mul_left,mul_assoc]
    exact mul_le_mul' le_rfl (mass n)
  apply (ENNReal.tsum_le_tsum tick).trans
  have workMeas (n : ℕ) : Measurable (fun e => (paidWork ctx key decode a n e : ENNReal)) :=
    measurable_from_nat.comp (paidWork_measurable ctx key decode a n)
  rw [ENNReal.tsum_mul_left,←lintegral_tsum (fun n => (workMeas n).aemeasurable)]
  exact mul_le_mul' le_rfl (lintegral_mono (paidWork_total ctx key decode a))

/-- The four multiplicities from the calibrated arithmetic ledger. -/
def batchQuota : Fin 4 → ℕ := ![300,32,112,13]

/-- The funded field and column hazards in all four roles consume at most
2^-132 per unit of expected attacker work over the whole interaction. -/
theorem adaptive_batch_457 (coins : Measure Tape) (dummy : Digest) :
    let μ := coins.prod law
    μ (⋃ role, fundedBatchFailure ctx key decode a (batchQuota role) role dummy) ≤
      (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle (setup ctx key decode) a μ := by
  intro μ
  apply (measure_iUnion_fintype_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => funded_batch_lifetime ctx key decode a coins (batchQuota i) i dummy)).trans
  rw [←Finset.sum_mul,←Finset.mul_sum]
  have total : ∑ i : Fin 4, (batchQuota i : ENNReal) = 457 := by
    simp [Fin.sum_univ_four,batchQuota]
    norm_num
  rw [total]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

/-- An actual batch hazard is either in the audited budget or it occurs
after this role's entire allowance on its own tick has been used. -/
theorem batch_failure_split (e : Tape × World) (n k : ℕ) (role : Fin 4) (dummy : Digest)
    (bad : batchAt ctx key decode a e n k role dummy) :
    e ∈ fundedBatchFailure ctx key decode a (batchQuota role) role dummy ∨
      batchQuota role * paidWork ctx key decode a n e ≤ batchCount ctx key decode a role e n k := by
  by_cases within : batchCount ctx key decode a role e n k < batchQuota role * paidWork ctx key decode a n e
  · exact Or.inl (Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨k,⟨batchAt_eligible ctx key decode a e n k role dummy bad,within⟩,bad⟩⟩)
  · exact Or.inr (Nat.le_of_not_gt within)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
