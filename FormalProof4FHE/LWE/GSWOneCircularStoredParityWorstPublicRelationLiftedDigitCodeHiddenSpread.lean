import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenMatches

/-! # Successful secrets cannot concentrate on few projections -/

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

noncomputable def projections (p : Plan k) (g : MatrixReader k)
    (C : CType) (H : HType) (E : AType) (e : Body k) :=
  (solvedVectors k p j g C H E e).image (projectionBits k T)

theorem joint_nonneg (t u : Secret k) (C : CType) : 0 ≤ jointHit k T t u C := by
  unfold jointHit
  split
  · exact mul_nonneg (hit_nonneg k _ _ _) (hit_nonneg k _ _ _)
  exact le_rfl

theorem match_nonneg (C : CType) : 0 ≤ matchCount k T j C :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ joint_nonneg k T _ _ _

theorem solutions_square (p : Plan k) (g : MatrixReader k)
    (C : CType) (H : HType) (E : AType) (e : Body k) :
    ((solvedVectors k p j g C H E e).card:ℝ)^2 ≤
      ((projections k T j p g C H E e).card:ℝ) * matchCount k T j C := by
  let S := solvedVectors k p j g C H E e
  have hs : S ⊆ side k j true := Finset.filter_subset _ _
  have hh (t : Secret k) (ht : t ∈ S) : hit k 0 t C = 1 :=
    ite_eq_left (Finset.mem_filter.mp ht).2.1
  refine (projected_square S (projectionBits k T)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (f := fun t ↦ ∑ u ∈ side k j true, jointHit k T t u C)
    (fun t _ _ ↦ Finset.sum_nonneg fun u _ ↦ joint_nonneg k T t u C))
  apply Finset.sum_le_sum
  intro t ht
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (f := fun u ↦ jointHit k T t u C) (fun u _ _ ↦ joint_nonneg k T t u C))
  apply Finset.sum_le_sum
  intro u hu
  simp only [projection_eq,jointHit,hh t ht,hh u hu,one_mul,le_refl]

noncomputable def projectedLoss (b : ℕ) (C : CType) :=
  ((2:ℝ)^b / Q^2) * matchCount k T j C

theorem projection_loss (p : Plan k) (g : MatrixReader k)
    (C : CType) (H : HType) (E : AType) (e : Body k) (b : ℕ)
    (h : (projections k T j p g C H E e).card ≤ 2^b) :
    (solvedMass k p j g C H E e)^2 ≤ projectedLoss k T j b C := by
  rw [solvedMass,div_pow,projectedLoss,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (solutions_square k T j p g C H E e).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (match_nonneg k T j C))

theorem projection_mean (hj : j ∉ T) (b : ℕ)
    (hb : b+k ≤ scale k ^ 5) (ht : b+T.card+depth k+k ≤ N) :
    hiddenMean k T (projectedLoss k T j b) ≤ (1/2:ℝ)^k + (1/2:ℝ)^k := by
  change hiddenMean k T (fun C ↦ (2:ℝ)^b / Q^2 * matchCount k T j C) ≤ _
  rw [hidden_factor]
  refine (mul_le_mul_of_nonneg_left (match_mean k T j hj)
    (by positivity : 0 ≤ (2:ℝ)^b / Q^2)).trans ?_
  rw [mul_add,div_pow,one_pow]
  apply add_le_add
  · have hq : 0 < Q := by positivity
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      mul_right_comm,← pow_add,sq]
    apply mul_le_mul_of_nonneg_right _ hq.le
    rw [hash_card,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hb
  rw [← size_identity]
  simp only [Secret,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,modulus,
    Nat.cast_pow,Nat.cast_ofNat]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ← mul_assoc,← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) ht

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
