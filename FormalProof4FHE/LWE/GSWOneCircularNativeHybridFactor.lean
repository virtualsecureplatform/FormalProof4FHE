import FormalProof4FHE.LWE.GSWOneCircularNativeCubeSecurity

/-! # Testing a residual table on the noisy projection -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHybrid
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

section

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "im" => HelperEntropy.Image k

local notation "cardS" => (Fintype.card (Bits (dimension k)) : ℝ)

open Mini.Remix (square_bound index_negligible poly_mono)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "Tmat" => Fin N → HelperEntropy.Image k

open IntervalCover.Circuit.Gates.Decode (queryPoly)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)

open NativeProtocol (atMessage orbit disclosed disclosed_le Efficient undo)
open Tangent.Clique (guessAt)

open NativeBias (dither dither_bound simulate shiftedView takeRows uniform_average
  iid_average pay payoff correlated independentMean mean_law mean_uniform)
open TFHE.NoiseBounds

open NativeCube (Room Enough lowBits)
variable {r b a : ℕ}
open NativeBias (Transfer)

local notation "Table" => (Fin N → HelperEntropy.Image k) → HelperEntropy.Image k → Bits N → ℝ
local notation "sparse" => (NativeHints.budget k : ℝ)
local notation "cost" => NativeHints.loss k
local notation "Wide" => ((k+1)^5 ≤ remaining k)

theorem sparse_values (hs : Wide) (F : im → Ks → ℝ)
    (h : ∀ z, ∑ s, (F z s)^2 ≤ sparse) (pick : Ks → im) :
    (𝔼 s, |F (pick s) s|) ≤ cost := by
  rw [NativeHints.loss,Real.le_sqrt (by positivity) (by positivity)]
  refine (square_mean Finset.univ_nonempty _).trans ?_
  simp only [sq_abs,Fintype.expect_eq_sum_div_card]
  rw [show cardS = (2:ℝ)^N by simp [Bits]]
  refine le_trans ?_ (budget_le k hs)
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ s, ∑ z, (F z s)^2 := Finset.sum_le_sum fun s _ ↦ Finset.single_le_sum
      (f := fun z ↦ (F z s)^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (pick s))
    _ = ∑ z, ∑ s, (F z s)^2 := Finset.sum_comm
    _ ≤ ∑ _ : im, sparse := Finset.sum_le_sum fun z _ ↦ h z
    _ = _ := by simp [mul_comm]

noncomputable def error (ψ : im → im) (J : Table) :=
  𝔼 s, |correlated ψ J s - independentMean J s|

theorem sparse_bound (hs : Wide) (ψ : im → im) (J : Table)
    (h : ∀ T z, ∑ s, (J T z s)^2 ≤ sparse) :
    error k ψ J ≤ cost + cost := by
  let L := fun (T : Tmat) (b : im) (s : Ks) ↦ J T (binarySubsetSum T s + ψ b) s
  refine mean_uniform k _ _ fun T ↦ mean_uniform k (L T) (J T) fun b ↦ ?_
  have ha := sparse_values k hs (J T) (h T) (fun s ↦ binarySubsetSum T s + ψ b)
  have hb := sparse_values k hs (J T) (h T) (fun _ ↦ b)
  refine le_trans ?_ (add_le_add ha hb)
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ ↦ abs_sub _ _

theorem difference_bound (ψ : im → im) (J K : Table) :
    error k ψ J ≤ error k ψ (J-K) + error k ψ K := by
  rw [error,error,error,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  have he : correlated ψ (J-K) s - independentMean (J-K) s =
      (correlated ψ J s - independentMean J s) - (correlated ψ K s - independentMean K s) := by
    simp only [correlated,independentMean,Pi.sub_apply,Finset.expect_sub_distrib]
    ring
  rw [he]
  simpa only [sub_zero] using abs_sub_le
    (correlated ψ J s - independentMean J s) (correlated ψ K s - independentMean K s) 0

theorem plus_bound (ψ : im → im) (J K : Table) :
    error k ψ (J+K) ≤ error k ψ J + error k ψ K := by
  simpa only [add_sub_cancel_right] using difference_bound k ψ (J+K) K

theorem approx_bound (ψ : im → im) (J : Table) {η : ℝ} (h : ∀ T z s, |J T z s| ≤ η) :
    error k ψ J ≤ η + η := by
  apply Finset.expect_le Finset.univ_nonempty
  intro s _
  unfold correlated independentMean
  refine uniform_average _ _ fun T ↦ uniform_average _ _ fun z ↦ ?_
  exact (abs_sub _ _).trans (add_le_add (h _ _ _) (h _ _ _))

theorem blend_bound (ψ : im → im) {I : Type} [Fintype I]
    (p : I → ℝ) (B : I → Table) (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    {a : ℝ} (h : ∀ i, error k ψ (B i) ≤ a) :
    error k ψ (fun T z s ↦ ∑ i, p i * B i T z s) ≤ a := by
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
    mul_le_mul_of_nonneg_left (h i) (hp i))
  rw [← Finset.sum_mul,hp',one_mul] at hu
  refine le_trans ?_ hu
  simp only [error,correlated,independentMean,Finset.expect_sum_comm,
    ← Finset.mul_expect,← Finset.sum_sub_distrib,← mul_sub]
  simp only [Finset.mul_expect,← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro s _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,abs_of_nonneg (hp _),le_refl]

end

/-! ## Comparing a factored response to an independent uniform image -/

section

open NativeSpan (factorCost productScore mixed_cauchy Factored squareMean tableRank via_rank)
open LeftoverHash (binarySubsetSum)
variable {n : ℕ} {I G : Type} [Fintype I] [AddCommGroup G] [Fintype G]
local notation "C" => Fin n → G
local notation "B" => Bits n
local notation "K" => (Fintype.card G : ℝ)

theorem deviation_linear (u : I → (C) → G → ℝ) (v : I → (B) → ℝ) (s t : B) :
    NativeHints.deviation t (productScore u v s) = ∑ i, NativeHints.deviation t (u i) * v i s := by
  simp only [NativeHints.deviation,productScore,Finset.expect_sum_comm,← Finset.expect_mul,
    sub_mul,Finset.sum_sub_distrib]

theorem energy (u : (C) → G → ℝ) :
    (𝔼 s, (NativeHints.deviation s u)^2) ≤ K * (𝔼 T, 𝔼 z, (u T z)^2) / 2^n := by
  rw [Fintype.expect_eq_sum_div_card,show (2:ℝ)^n = (Fintype.card (Bits n) : ℝ) by simp [Bits]]
  exact div_le_div_of_nonneg_right (NativeSpan.deviation_energy u) (by positivity)

theorem factor (u : I → (C) → G → ℝ) (v : I → (B) → ℝ) :
    (𝔼 s, |NativeHints.deviation s (productScore u v s)|)^2 ≤ factorCost u v * K / 2^n := by
  simp_rw [deviation_linear]
  refine (mixed_cauchy (fun i s ↦ NativeHints.deviation s (u i)) v).trans ?_
  have he : (𝔼 s, ∑ i, (NativeHints.deviation s (u i))^2) ≤
      K * (𝔼 T, 𝔼 z, ∑ i, (u i T z)^2) / 2^n := by
    simp only [Finset.expect_sum_comm,Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_le_sum fun i _ ↦ energy (u i)
  refine (mul_le_mul_of_nonneg_right he (Finset.expect_nonneg
    (fun s _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans_eq ?_
  unfold factorCost
  ring

theorem factored (J : (B) → (C) → G → ℝ) {L : ℝ} (h : Factored J L) :
    (𝔼 s, |NativeHints.deviation s (J s)|)^2 ≤ L * K / 2^n := by
  obtain ⟨I,hI,u,v,rfl,h⟩ := h
  exact (factor u v).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) (by positivity))

theorem ranked (J : (B) → (C) → G → ℝ) {L : ℕ}
    (h : tableRank J ≤ L) (hb : ∀ s T z, |J s T z| ≤ 1) :
    (𝔼 s, |NativeHints.deviation s (J s)|)^2 ≤ L * K / 2^n := by
  have hs : squareMean J ≤ 1 := by
    refine Finset.expect_le Finset.univ_nonempty fun T _ ↦
      Finset.expect_le Finset.univ_nonempty fun z _ ↦
        Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb s T z) 2
  have he := (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) (tableRank J))).trans
    (show (1:ℝ) * tableRank J ≤ L by rw [one_mul];exact Nat.cast_le.mpr h)
  exact (factored J (via_rank J)).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)) (by positivity))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeHybrid
