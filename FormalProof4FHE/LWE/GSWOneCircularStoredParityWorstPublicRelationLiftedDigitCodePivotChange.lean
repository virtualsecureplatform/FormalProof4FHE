import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotMix

/-! # Changing the signal and the answer while retaining the planted matrix -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

structure Diffuse (K : Weights k) (r : ℕ) : Prop where
  nonneg : ∀ t u, 0 ≤ K t u
  marginal : ∀ u, ∑ t, K t u = 1
  energy : massSq k K ≤ (r:ℝ) * Q

theorem mix_mean (K : Weights k) (J : Panel k) (r : ℕ) (hk : Diffuse k K r) :
    singleMean k (mix k K J) = singleMean k J := by
  unfold singleMean
  apply congrArg (expectation matrices)
  funext C
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  simp only [mix]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,hk.marginal,one_mul]

theorem bounded_power (J : Panel k) (hj : ∀ C t, 0 ≤ J C t ∧ J C t ≤ 1) :
    powerOf k J ≤ Q * singleMean k J := by
  rw [powerOf,div_le_iff₀ (by positivity : 0 < Q),mul_right_comm,← sq,size_identity k |>.symm,
    singleMean,← expectation_const_mul]
  apply Span.mono_E
  intro C
  rw [PiLp.norm_sq_eq_of_L2,SquaredBias.expectation_uniform_eq_sum_div,
    mul_div_cancel₀ _ (by positivity : Dcard ≠ 0)]
  apply Finset.sum_le_sum
  intro t _
  change ‖J C t‖^2 ≤ J C t
  rw [Real.norm_eq_abs,sq_abs]
  obtain ⟨h,g⟩ := hj C t
  nlinarith

theorem mixed_bound (J : Panel k) (hj : ∀ C t, 0 ≤ J C t ∧ J C t ≤ 1) (v : Y) (K : Weights k) (r : ℕ) (hk : Diffuse k K r) :
    forcedMean k v (mix k K J) ≤ (N:ℝ) *
      (Real.sqrt ((r:ℝ) * singleMean k J) + singleMean k J) := by
  have hn (C t) : 0 ≤ mix k K J C t := Finset.sum_nonneg fun u _ ↦
    mul_nonneg (hk.nonneg t u) (hj C u).1
  refine (forced_le_sum k v (mix k K J) hn).trans ?_
  conv_rhs => lhs; rw [← Fintype.card_fin N, ← Finset.card_univ]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  let T := translated k v J j
  have hb : gapOf k (blank k) (mix k K T)^2 ≤ (r:ℝ) * singleMean k J := by
    refine (mix_gap k K T (blank k)).trans ?_
    refine (mul_le_mul (div_le_div_of_nonneg_right hk.energy (by positivity : 0 ≤ Dcard))
      ((translated_power k v J j).le.trans (bounded_power k J hj))
      (power_nonneg k _) (by positivity)).trans_eq ?_
    rw [size_identity]
    field_simp
  have hh := Real.le_sqrt_of_sq_le hb
  rw [gapOf,mix_mean k K T r hk,show singleMean k T = singleMean k J from
    translated_mean k v J j] at hh
  exact sub_le_iff_le_add.mp hh

theorem change_bound (f : Guess k) (v : Y) (K : Weights k) (r : ℕ) (hk : Diffuse k K r) :
    forcedMean k v (mix k K (responseAt k f v)) ≤ (N:ℝ) *
      (Real.sqrt ((r:ℝ) * freeRate k f v) + freeRate k f v) :=
  mixed_bound k _ (response_range k f v) v K r hk

open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem mixed_small (P : Polynomial ℕ) (J : ∀ j, Panel j)
    (hj : ∀ j C t, 0 ≤ J j C t ∧ J j C t ≤ 1)
    (h : negligible (fun j ↦ ENNReal.ofReal (singleMean j (J j))))
    (v : ∀ j, Fin (size j) → ZMod (modulus j))
    (K : ∀ j, Weights j) (hk : ∀ j, Diffuse j (K j) (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (forcedMean j (v j) (mix j (K j) (J j)))) := by
  let p : Polynomial ℕ := 2 * (Polynomial.X + 1)^5
  refine negligible_of_le ?_ (scaled p (negligible_ofReal_add (root_small (scaled P h)) h))
  intro j
  have hn : p.eval j = dimension j := by
    simp [p,dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]
  rw [hn]
  exact ENNReal.ofReal_le_ofReal (mixed_bound j _ (hj j) _ _ _ (hk j))

theorem change_small (hl : Hard size) (B P : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) (i : ∀ j, Fin (size j))
    (K : ∀ j, Weights j) (hk : ∀ j, Diffuse j (K j) (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (forcedMean j (pivot (i j))
      (mix j (K j) (responseAt j (F j) (pivot (i j)))))) :=
  mixed_small P _ (fun j ↦ response_range j _ _) (free_small hl B F hf i) _ K hk

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
