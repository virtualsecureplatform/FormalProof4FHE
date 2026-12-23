import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackPoint

/-! # Simultaneous soundness over all corrected guesses -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Point
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (Monomial monomialValue)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)

open Rigidity.Public (wrong other other_bound wrong_nonneg)

noncomputable def volume :=
  (2:ℝ)^N * (2*(wideRadius k:ℝ)+1)^M / (modulus k:ℝ)^M

theorem margin_all (hk : 2 ≤ k) : 2^N * volume k ≤ (1/2:ℝ)^k := by
  have hm : N + N + k ≤ M := by
    have h : (N+1) * 2 ≤ growth k :=
      Nat.mul_le_mul_left _ (by unfold scale; nlinarith)
    unfold count errorCount publicSamples
    omega
  have hw : 2 * (2 * wideRadius k + 1) ≤ modulus k := by
    have hp : 0 < wideRadius k := by unfold wideRadius weight radius; positivity
    have h : 8 * wideRadius k ≤ modulus k := by
      rw [← radius_eq k (by omega)]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 3 ≤ scale k by unfold scale; omega))
    omega
  have hq : 0 < modulus k := by unfold modulus; positivity
  rw [volume,← mul_div_assoc,← mul_assoc,← pow_add,div_pow,one_pow,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_right_comm,← pow_add]
  exact_mod_cast (Nat.mul_le_mul_right ((2 * wideRadius k + 1)^M)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hm)).trans
      (by rw [← mul_pow]; exact Nat.pow_le_pow_left hw _)

theorem per_guess (a : Secret k) :
    expectation (source k) (fun x ↦ wrong k (moved k x a)) ≤ volume k := by
  simp only [source,Pair.instanceDraw,Span.bind_E,expectation_pure,wrong,moved]
  rw [← expectation_const ($ᵗ Secret k) (volume k)]
  apply Span.mono_E
  intro s
  rw [Rigidity.Public.swap _ _ (fun A e ↦ other (native k) (publicSamples k)
    (wideRadius k) s (A + delta k (orient k) a,binaryEmbed s ᵥ* A + e))]
  rw [← expectation_const (ProbComp.sampleIID M (fresh k)) (volume k)]
  apply Span.mono_E
  intro e
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  let U := delta k (orient k) a
  refine le_trans (le_of_eq ?_) (other_bound (native k) (publicSamples k)
    (wideRadius k) s (e - binaryEmbed s ᵥ* U))
  refine Fintype.expect_equiv (Equiv.addRight U) _ _ fun A ↦ ?_
  simp only [Equiv.coe_addRight,vecMul_add,U]
  rw [show ∀ b d e : Body k, b + d + (e - d) = b + e from fun _ _ _ ↦ by abel]

def Sound (x : Sample k) : Prop :=
  ∀ a t : Secret k, passes k x a t = true → t = x.1

noncomputable def bad (x : Sample k) : ℝ := if Sound k x then 0 else 1

theorem defect (x : Sample k) :
    bad k x ≤ ∑ a, wrong k (moved k x a) := by
  have hn (a) (_ : a ∈ Finset.univ) := wrong_nonneg k (moved k x a)
  unfold bad
  split
  · exact Finset.sum_nonneg hn
  next h =>
    unfold Sound at h
    push Not at h
    obtain ⟨a,t,ht,he⟩ := h
    apply le_trans _ (Finset.single_le_sum hn (Finset.mem_univ a))
    unfold wrong other
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ ?_) (Finset.mem_univ t))
    · exact le_of_eq (ite_eq_left (And.intro he ht)).symm
    split <;> norm_num

theorem sound (hk : 2 ≤ k) :
    expectation (source k) (bad k) ≤ (1/2:ℝ)^k := by
  apply (Span.mono_E _ (defect k)).trans
  have he : expectation (source k) (fun x ↦ ∑ a, wrong k (moved k x a)) =
      ∑ a, expectation (source k) (fun x ↦ wrong k (moved k x a)) := by
    simp only [expectation,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦ per_guess k a)).trans
  simpa [Secret,Bits] using margin_all k hk

noncomputable def emptySecret (x : Sample k) : ℝ :=
  if x.1 = Eliminate.origin N then 1 else 0

theorem empty_bound :
    expectation (source k) (emptySecret k) ≤ (1/2:ℝ)^k := by
  have ht : k ≤ N := by
    unfold dimension RecursiveFeatureBootstrapParameters.dimension
      RecursiveFeaturePublicKeyParameters.dimension binaryDimension
    have h := Nat.le_self_pow (show 5 ≠ (0:ℕ) by decide) (scale k)
    unfold scale at *
    omega
  simp only [source,Pair.instanceDraw,Span.bind_E,expectation_pure,emptySecret]
  rw [SquaredBias.expectation_uniform_eq_sum_div]
  simp only [Bits,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_pow,one_pow]
  have he (s : Secret k) :
      (expectation ($ᵗ AType) fun _ ↦ expectation (ProbComp.sampleIID M (fresh k))
        fun _ ↦ if s = Eliminate.origin N then (1:ℝ) else 0) =
      if s = Eliminate.origin N then 1 else 0 := by
    rw [expectation_const,expectation_const]
  simp only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^k) (pow_le_pow_right₀ (by norm_num) ht)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Point
