import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeBinding

/-! # Counting distinct openings and repeated replies on a uniform matrix -/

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

/-- Possible second answers other than the known opening. -/
noncomputable def alternatives (s : Secret k) (C : CType) :=
  Finset.univ.filter fun b ↦ s ≠ b ∧ imageOf k C s = imageOf k C b

theorem opening_mass (s b : Secret k) :
    Q * (expectation matrices fun C ↦
      if b ∈ alternatives k s C then (1:ℝ) else 0) ≤ 1 := by
  by_cases h : s = b
  · simp [alternatives,h,expectation_const]
  simp only [alternatives,Finset.mem_filter,Finset.mem_univ,true_and,Ne,h,not_false_eq_true]
  rw [← plant_law k s b h (fun _ ↦ 1),expectation_const]

theorem alternative_mean (s : Secret k) :
    Q * (expectation matrices fun C ↦ ((alternatives k s C).card : ℝ)) ≤ Dcard := by
  have he (C : CType) : ((alternatives k s C).card : ℝ) =
      ∑ b, if b ∈ alternatives k s C then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [he]
  rw [Span.sum_E _ (fun b C ↦ if b ∈ alternatives k s C then (1:ℝ) else 0),Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ opening_mass k s b)).trans_eq ?_
  simp

noncomputable def acceptedSet (J : Panel k) (C : CType) :=
  Finset.univ.filter fun t ↦ J C t = 1

def BitPanel (J : Panel k) : Prop := ∀ C t, J C t = 0 ∨ J C t = 1

def Sound (f : Guess k) (u : Context k) (J : Panel k) : Prop :=
  ∀ C t, J C t = 1 → evaluateAt k f u t C ∈ alternatives k u.2.2.2 C

def Multiplicity (f : Guess k) (u : Context k) (J : Panel k) (m : ℕ) : Prop :=
  ∀ C b, ((acceptedSet k J C).filter fun t ↦ evaluateAt k f u t C = b).card ≤ m

theorem count_replies (f : Guess k) (u : Context k) (J : Panel k) (m : ℕ)
    (hs : Sound k f u J) (hm : Multiplicity k f u J m) (C : CType) :
    (acceptedSet k J C).card ≤ (alternatives k u.2.2.2 C).card * m := by
  have h : ∀ t ∈ acceptedSet k J C, evaluateAt k f u t C ∈ alternatives k u.2.2.2 C :=
    fun t ht ↦ hs C t (Finset.mem_filter.mp ht).2
  rw [Finset.card_eq_sum_ones (acceptedSet k J C),← Finset.sum_fiberwise_of_maps_to
    (g := fun t ↦ evaluateAt k f u t C) h]
  simp only [← Finset.card_eq_sum_ones]
  refine (Finset.sum_le_sum (s := alternatives k u.2.2.2 C) (fun b _ ↦ hm C b)).trans_eq ?_
  simp

theorem multiplicity_bound (f : Guess k) (u : Context k) (J : Panel k) (m : ℕ)
    (hj : BitPanel k J) (hs : Sound k f u J) (hm : Multiplicity k f u J m) :
    singleMean k J ≤ (m:ℝ) / Q := by
  have he (C : CType) : (expectation secrets (J C)) ≤
      (m:ℝ) / Dcard * ((alternatives k u.2.2.2 C).card : ℝ) := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h : ∑ t, J C t = ((acceptedSet k J C).card : ℝ) := by
      trans ∑ t, if J C t = 1 then (1:ℝ) else 0
      · apply Finset.sum_congr rfl
        intro t _
        rcases hj C t with ht|ht <;> norm_num [ht]
      rw [← Finset.sum_filter]
      simp [acceptedSet]
    rw [h,mul_comm]
    exact_mod_cast count_replies k f u J m hs hm C
  refine (Span.mono_E matrices he).trans ?_
  rw [expectation_const_mul,le_div_iff₀ (by positivity)]
  have ha := mul_le_mul_of_nonneg_left (alternative_mean k u.2.2.2)
    (by positivity : 0 ≤ (m:ℝ) / Dcard)
  rw [div_mul_cancel₀ _ (by positivity : Dcard ≠ 0)] at ha
  exact le_trans (by apply le_of_eq; ring) ha

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
