import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenTypicalGame

/-! # A second moment bound for the number of matching projected secrets -/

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

noncomputable def jointHit (t u : Secret k) (C : CType) :=
  if agreesOff k T t u then hit k 0 t C * hit k 0 u C else 0

noncomputable def matchCount (C : CType) :=
  ∑ t ∈ side k j true, ∑ u ∈ side k j true, jointHit k T t u C

theorem joint_mean (hj : j ∉ T) (t u : Secret k) (ht : t j = true) (hu : u j = true) :
    Q^2 * hiddenMean k T (jointHit k T t u) ≤
      (if t = u then Q else 0) + (if agreesOff k T t u then (modulus k : ℝ) else 0) := by
  change Q^2 * hiddenMean k T (fun C ↦ jointHit k T t u C) ≤ _
  by_cases h : agreesOff k T t u
  · simp only [jointHit,h,ite_true,sq,mul_assoc,anchored_pair k T j hj t u ht hu]
    by_cases he : t = u
    · subst u
      have he : coincides k t t = fun _ ↦ (1:ℝ) := by funext C; simp [coincides]
      rw [he,hidden_const,mul_one,ite_eq_left rfl]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    rw [ite_eq_right he,zero_add]
    exact disclosed_collision k T t u he
  simp only [jointHit,ite_eq_right h,hidden_const,mul_zero,add_zero]
  split <;> positivity

theorem match_mean (hj : j ∉ T) :
    hiddenMean k T (matchCount k T j) ≤ Q + (2:ℝ)^T.card * modulus k := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Q^2)
  unfold matchCount
  rw [hidden_sum,Finset.mul_sum]
  have hs : ((side k j true).card:ℝ) ≤ Q^2 := by rw [sides_half]; linarith [sq_nonneg Q]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity :
    0 ≤ Q + (2:ℝ)^T.card * modulus k))
  conv_rhs => rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro t ht
  rw [hidden_sum,Finset.mul_sum]
  refine (Finset.sum_le_sum (s := side k j true) (fun u hu ↦ joint_mean k T j hj t u
    (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hu).2)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left ht,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast agreements_card k T t (side k j true)) (Nat.cast_nonneg _))

def projectionBits (t : Secret k) : Secret k := fun i ↦ if i ∈ T then false else t i

theorem projection_eq (t u : Secret k) :
    projectionBits k T t = projectionBits k T u ↔ agreesOff k T t u := by
  constructor
  · intro h i hi
    simpa [projectionBits,hi] using congrFun h i
  intro h
  funext i
  by_cases hi : i ∈ T
  · simp [projectionBits,hi]
  simp [projectionBits,hi,h i hi]

theorem projected_square {A B : Type} [DecidableEq B] (S : Finset A) (c : A → B) :
    (S.card:ℝ)^2 ≤ ((S.image c).card:ℝ) *
      (∑ s ∈ S, ∑ t ∈ S, if c s = c t then (1:ℝ) else 0) := by
  let f := fun y ↦ ∑ s ∈ S, if c s = y then (1:ℝ) else 0
  have he : ∑ y ∈ S.image c, f y = (S.card:ℝ) := by
    unfold f
    rw [Finset.sum_comm]
    simpa using (Finset.sum_congr (s₂ := S) (g := fun _ ↦ (1:ℝ)) rfl
      (fun s hs ↦ show (∑ y ∈ S.image c, if c s = y then (1:ℝ) else 0) = 1 by
        rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_image_of_mem c hs)]))
  have ht : ∑ y ∈ S.image c, (f y)^2 =
      ∑ s ∈ S, ∑ t ∈ S, if c s = c t then (1:ℝ) else 0 := by
    simp only [sq,f,Finset.sum_mul,ite_mul,zero_mul,one_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_image_of_mem c hs)]
    simp only [@eq_comm _ (c s)]
  rw [← he,← ht]
  exact sq_sum_le_card_mul_sum_sq

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
