import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenTag

/-! # Lists of labels chosen after the entire matrix and coins are visible -/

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

open Correction.Affine.Digits.Feedback (Plan delta)
open FormalProof4FHE.BlockBinary

open Correction.Affine.Rigidity.Public.Rows.Projection
open LatticeCrypto TFHE.NoiseBounds
local notation "V" => Fin N → R
local notation "U" => Fin (size k - 1)
local notation "A0" => Matrix U (Fin N) R
local notation "Challenge" => A0 × (Fin N → R)
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "smallErr" => ProbComp.sampleIID N chi
local notation "smallLWE" => binary (size k - 1) N chi
local notation "blanks" => ($ᵗ (Fin N → R))

local notation "Rtail" => (U → R)
local notation "Qt" => (Fintype.card Rtail : ℝ)
variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

variable {I : Type} [DecidableEq I] (tag : Secret k → I)

open Lift.Full.Leakage.Slice.Cycle (square_mean)

theorem hidden_jensen (F : CType → ℝ) :
    (hiddenMean k T F)^2 ≤ hiddenMean k T (fun C ↦ F C ^ 2) := by
  unfold hiddenMean
  refine (square_mean _ _).trans ?_
  apply Span.mono_E
  intro r
  exact square_mean _ _

theorem tagged_square (C : CType) (S : Finset (Secret k)) (hs : S ⊆ side k j true)
    (hz : ∀ t ∈ S, imageOf k C t = 0) :
    (S.card:ℝ)^2 ≤ ((S.image tag).card:ℝ) * taggedPairs k j tag C := by
  have hh (t : Secret k) (ht : t ∈ S) : hit k 0 t C = 1 := ite_eq_left (hz t ht)
  refine (projected_square S tag).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (f := fun t ↦ ∑ u ∈ side k j true, taggedHit k tag t u C)
    (fun t _ _ ↦ Finset.sum_nonneg fun u _ ↦ tagged_nonneg k tag t u C))
  apply Finset.sum_le_sum
  intro t ht
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (f := fun u ↦ taggedHit k tag t u C) (fun u _ _ ↦ tagged_nonneg k tag t u C))
  apply Finset.sum_le_sum
  intro u hu
  simp only [taggedHit,hh t ht,hh u hu,one_mul,le_refl]

theorem tagged_bound (hj : j ∉ T) (m b : ℕ)
    (hm : ∀ t, ((side k j true).filter fun u ↦ tag t = tag u).card ≤ m)
    (S : CType → Finset (Secret k)) (hs : ∀ C, S C ⊆ side k j true)
    (hz : ∀ C t, t ∈ S C → imageOf k C t = 0)
    (hl : ∀ C, ((S C).image tag).card ≤ 2^b) :
    (hiddenMean k T fun C ↦ ((S C).card:ℝ) / Q)^2 ≤
      (2:ℝ)^b / Q^2 * (Q + (2:ℝ)^T.card * modulus k + m) := by
  refine (hidden_jensen k T _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tagged_mean k T j tag hj m hm)
    (by positivity : 0 ≤ (2:ℝ)^b / Q^2))
  rw [← hidden_factor]
  apply hidden_mono
  intro C
  rw [div_pow,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (tagged_square k j tag C _ (hs C) (hz C)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hl C) (tagged_pairs_nonneg k j tag C))

theorem tag_cost (b m : ℕ) (hb : b+k ≤ scale k ^ 5)
    (ht : b+T.card+depth k+k ≤ N) (hm : b+m+k ≤ N) :
    (2:ℝ)^b / Q^2 * (Q + (2:ℝ)^T.card * modulus k + ↑(2^m:ℕ)) ≤
      (1/2:ℝ)^k + (1/2:ℝ)^k + (1/2:ℝ)^k := by
  rw [mul_add,mul_add,div_pow,one_pow]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · have hq : 0 < Q := by positivity
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      mul_right_comm,← pow_add,sq]
    apply mul_le_mul_of_nonneg_right _ hq.le
    rw [hash_card,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hb
  · rw [← size_identity]
    simp only [Secret,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,modulus,
      Nat.cast_pow,Nat.cast_ofNat]
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      ← mul_assoc,← pow_add,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) ht
  rw [← size_identity]
  simp only [Secret,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hm

noncomputable def tagLoss := Real.sqrt ((1/2:ℝ)^k + (1/2:ℝ)^k + (1/2:ℝ)^k)

theorem tag_loss_small : negligible (fun i ↦ ENNReal.ofReal (tagLoss i)) := by
  have h := DiscreteGaussianTail.half_pow_negligible
  exact root_small (negligible_ofReal_add (negligible_ofReal_add h h) h)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
