import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeMultiplicity

/-! # Tradeoff between rank and the number of secrets per accepted answer -/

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

theorem sound_uniform (f : Guess k) (u : Context k) (J : Panel k)
    (hj : BitPanel k J) (hs : Sound k f u J)
    (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    singleMean k J ≤ peak k ((feedPoly+B).eval k) := by
  rw [singleMean,swap matrices secrets]
  conv_rhs => rw [← expectation_const secrets (peak k ((feedPoly+B).eval k))]
  apply Span.mono_E
  intro t
  have h := (best_exists k ((feedPoly+B).eval k)).choose_spec.choose_spec.2
    (evaluateAt k f u t) u.2.2.2 (evaluation_small k f u t B hf)
  rw [collisionRate,Fintype.expect_eq_sum_div_card,← SquaredBias.expectation_uniform_eq_sum_div] at h
  refine le_trans ?_ h
  apply Span.mono_E
  intro C
  rcases hj C t with he|he
  · rw [he]
    split <;> norm_num
  have hv : collide k (fun _ ↦ u.2.2.2) (evaluateAt k f u t) C :=
    (Finset.mem_filter.mp (hs C t he)).2
  rw [he,ite_eq_left hv]

theorem tradeoff (f : Guess k) (u : Context k) (J : Panel k) (m : ℕ)
    (hj : BitPanel k J) (hs : Sound k f u J) (hm : Multiplicity k f u J m) :
    (plantedMean k u.2.2.2 J - singleMean k J)^2 ≤
      ((panelRank k J * m : ℕ) : ℝ) / Dcard := by
  refine (panel_bound k _ J hj).trans ?_
  refine (mul_le_mul_of_nonneg_left (multiplicity_bound k f u J m hj hs hm)
    (by positivity : 0 ≤ (panelRank k J : ℝ) / Q)).trans_eq ?_
  rw [size_identity,Nat.cast_mul,div_mul_div_comm,sq]

def Economical (f : Guess k) (u : Context k) (J : Panel k) : Prop :=
  BitPanel k J ∧ Sound k f u J ∧ ∃ m : ℕ, Multiplicity k f u J m ∧
    panelRank k J * m * 2^k ≤ Fintype.card (Secret k)

theorem economical_bound (f : Guess k) (u : Context k) (J : Panel k)
    (h : Economical k f u J) (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    plantedMean k u.2.2.2 J ≤ Real.sqrt ((1/2:ℝ)^k) + peak k ((feedPoly+B).eval k) := by
  obtain ⟨hj,hs,m,hm,hr⟩ := h
  refine le_trans ?_ (add_le_add le_rfl (sound_uniform k f u J hj hs B hf))
  apply sub_le_iff_le_add.mp
  apply Real.le_sqrt_of_sq_le
  refine (tradeoff k f u J m hj hs hm).trans ?_
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hr

def Extends (f : Guess k) (u : Context k) (J : Panel k) : Prop :=
  ∀ C t, u.2.2.2 ≠ t → imageOf k C u.2.2.2 = imageOf k C t →
    evaluateAt k f u u.2.2.2 C = u.2.2.2 → evaluateAt k f u t C = t → J C t = 1

theorem extends_bound (f : Guess k) (u : Context k) (J : Panel k)
    (hj : BitPanel k J) (hx : Extends k f u J) :
    (expectation secrets fun t ↦ if u.2.2.2 = t then 0 else expectation matrices fun C ↦
      let A := plant k u.2.2.2 t C
      rightAnswer k f u.1 u.2.1 u.2.2.1 A u.2.2.2 * rightAnswer k f u.1 u.2.1 u.2.2.1 A t)
    ≤ plantedMean k u.2.2.2 J := by
  apply Span.mono_E
  intro t
  have hn (A : CType) : 0 ≤ J A t := by rcases hj A t with h|h <;> norm_num [h]
  by_cases h : u.2.2.2 = t
  · rw [ite_eq_left h]
    conv_lhs => rw [← expectation_const matrices (0:ℝ)]
    exact Span.mono_E _ fun _ ↦ hn _
  rw [ite_eq_right h]
  apply Span.mono_E
  intro C
  have he := plant_eq k _ _ h C
  simp only [rightAnswer,predict_query,← he]
  split
  next ha =>
    split
    next hb => rw [hx _ _ h he ha hb,one_mul]
    rw [mul_zero]
    exact hn _
  rw [zero_mul]
  exact hn _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
