import FormalProof4FHE.LWE.GSWOneCircularMarkerReportsSecurity

/-! # Moment comparison from disjoint subcubes on nonzero outputs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ZeroLeaves
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativePublic (run)
open NativeParity (accept)
open Tangent.Clique.Direct
open NativeShift (shifted shifted_gates shift_ideal)
open MaskCoins (stamp phase signal assign assign_at assign_out coins coins_at)
open StoredParity.Circuit (Circular)
open NativeMoment (Free size_free positions positions_mem vary unchanged abs_power free_card
  Covers integrate_sign image_covers reserve order valid)

/-! ## Averaging adaptive certificates only where the response is nonzero -/

section

variable {n u : ℕ}
local notation "Fn" => Bits n → ℝ

/-- Only nonzero outputs need a certificate. The selected positions
and output are constant under all changes in those positions. -/
def Supported (u : ℕ) (J : Fn) :=
  (∀ s, |J s| ≤ 1) ∧
    ∃ L : Bits n → Free n u, ∀ s, J s ≠ 0 → ∀ y,
      (∀ i ∉ (L s).val, y i = s i) → L y = L s ∧ J y = J s

theorem average {J : Fn} (h : Supported u J) (F : Fn) :
    ∃ L : Bits n → Free n u, (𝔼 s, F s * J s) =
      𝔼 s, (𝔼 x : Bits u, F (vary (L s) s x)) * J s := by
  obtain ⟨_,L,hl⟩ := h
  refine ⟨L,?_⟩
  have he (x : Bits u) : (𝔼 s, F s * J s) = 𝔼 s, F (vary (L s) s x) * J s := by
    let p := fun s ↦ if J s = 0 then s else vary (L s) s x
    have hp (s) : L (p s) = L s ∧ J (p s) = J s := by
      by_cases hs : J s = 0
      · simp [p,hs]
      rw [show p s = vary (L s) s x from ite_eq_right hs]
      exact hl s hs _ (unchanged _ _ _)
    have hi : Function.Involutive p := by
      intro s
      by_cases hs : J s = 0
      · simp [p,hs]
      change (if J (p s) = 0 then p s else vary (L (p s)) (p s) x) = s
      rw [(hp s).2,(hp s).1,ite_eq_right hs]
      funext i
      simp [p,hs,vary,Parity.combine]
    symm
    apply Fintype.expect_equiv hi.toPerm
    intro s
    change _ = F (p s) * J (p s)
    rw [(hp s).2]
    by_cases hs : J s = 0 <;> simp [p,hs]
  simp only [Finset.expect_mul]
  rw [Finset.expect_comm]
  simp only [← he,Finset.expect_const Finset.univ_nonempty]

theorem leaf_bound (a : ℕ) (ha : 0 < a) {J : Fn} (h : Supported u J) (F : Fn) :
    (𝔼 s, F s * J s) ^ (2^(2*a)) ≤
      ∑ S : Free n u, 𝔼 s, (𝔼 x, F (vary S s x)) ^ (2^(2*a)) := by
  obtain ⟨L,he⟩ := average h F
  rw [he,← Finset.expect_sum_comm]
  refine (NativeCube.mean_power _ _).trans (Finset.expect_le_expect (fun s _ ↦ ?_))
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun S : Free n u ↦ (𝔼 x, F (vary S s x)) ^ (2^(2*a)))
    (fun _ _ ↦ by rw [← abs_power _ a ha]; positivity) (Finset.mem_univ (L s)))
  rw [← abs_power _ a ha,← abs_power (𝔼 x, F (vary (L s) s x)) a ha,abs_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (abs_nonneg _) (h.1 s)) _

end

/-! ## Moment comparison with certificates only on the support -/

section

open NativeCube (Balanced)
open NativeMoment (restricted lift_vary)
variable {n u : ℕ}
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "K" => (Fintype.card G : ℝ)
local notation "Fn" => Bits n → ℝ
local notation "Scores" => (Fin n → G) → G → Bits n → ℝ
open NativeBias (deviation sampleAt integrate correlated independentMean deviation_bound)
open NativeCube (Representative deviation_balanced mean_power)

theorem adaptive (a : ℕ) (ha : 0 < a) (hG : Covers (2*a) G)
    (f : G → ℝ) (hf : ∀ z, |f z| ≤ 1) (hb : Balanced (2*a) f)
    (W : Fn) (hw : ∀ s, |W s| ≤ 1)
    (J : Scores) (h : ∀ T z, Supported u (J T z)) :
    (𝔼 T, 𝔼 z, 𝔼 s, sampleAt f T z s * W s * J T z s)^(2^(2*a)) ≤
      (n.choose u : ℝ) * (K^(2^(2*a)-1) * (1/(2:ℝ)^a)^u) := by
  refine (mean_power _ _).trans (le_trans (Finset.expect_le_expect fun T _ ↦
    (mean_power _ _).trans (Finset.expect_le_expect fun z _ ↦
      leaf_bound a ha (h T z) (fun s ↦ sampleAt f T z s * W s))) ?_)
  simp only [Finset.expect_sum_comm]
  calc
    _ ≤ ∑ _ : Free n u, K^(2^(2*a)-1) * (1/(2:ℝ)^a)^u := by
      apply Finset.sum_le_sum
      intro S _
      conv_lhs => arg 2; ext T; rw [Finset.expect_comm]
      rw [Finset.expect_comm]
      exact Finset.expect_le Finset.univ_nonempty fun s _ ↦
        restricted a ha hG (lift_vary G S s) f hf hb W hw
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,free_card,nsmul_eq_mul]

theorem accurate (k : ℕ) (F : HelperEntropy.Observation k → Bits (dimension k) → ℝ)
    (hf : ∀ X, Supported (reserve k) (F X)) :
    NativeHybrid.Accurate k (2*order k) F ((1/2:ℝ)^k) := by
  intro Y
  let a := order k
  have hv := NativeMoment.valid k
  let D := NativeCube.lowBits k (2*a)
  let J := fun T z ↦ F (Y T z)
  obtain ⟨W,hw,he⟩ := integrate_sign D J
  apply le_of_pow_le_pow_left₀ (by positivity : 2^(2*a) ≠ (0:ℕ)) (by positivity)
  change (𝔼 s, |correlated D J s - independentMean J s|) ^ (2^(2*a)) ≤ _
  rw [he,mul_pow]
  have ha := adaptive a hv.1 (image_covers k _) _ (deviation_bound D)
    (deviation_balanced D (NativeCube.representative k _)) W hw J (fun _ _ ↦ hf _)
  refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
  rw [NativeAux.image_card,Nat.cast_pow,Nat.cast_ofNat]
  exact NativeMoment.small hv.2.2.1 hv.2.2.2

end

end FormalProof4FHE.LWE.GSWOneCircular.ZeroLeaves
