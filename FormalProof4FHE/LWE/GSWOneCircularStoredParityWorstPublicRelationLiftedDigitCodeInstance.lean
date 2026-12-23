import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeCommon

/-! # One uniform modular instance, with only the high quadratic terms supplied -/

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

theorem target_close : tvDist (hashed (imageOf k)) ($ᵗ Key) ≤ targetLoss k := by
  have hh := leftover_hash_lemma (imageOf k) (Disclosure.Selective.Adaptive.universal k)
  simpa only [LeftoverHash.ideal,targetLoss,Triangle.FreeMask.Extract.loss,Secret,Fintype.card_fun,
    Fintype.card_fin,ZMod.card,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] using hh

theorem target_bound (J : Key → ℝ) (hj : ∀ x, |J x| ≤ 1) :
    |expectation (hashed (imageOf k)) J - expectation ($ᵗ Key) J| ≤
      targetLoss k + targetLoss k := by
  refine (abs_expectation_sub_le_two_mul_bound_mul_tvDist _ _ _ 1 hj).trans ?_
  rw [mul_one,two_mul]
  exact add_le_add (target_close k) (target_close k)

noncomputable def fiber (A : CType) (y : Y) :=
  Finset.univ.filter fun s ↦ imageOf k A s = y

noncomputable def conditional (J : CType → Secret k → ℝ) (p : Key) :=
  (∑ s ∈ fiber k p.1 p.2, J p.1 s) / (fiber k p.1 p.2).card

theorem conditional_law (J : CType → Secret k → ℝ) :
    expectation (hashed (imageOf k)) (conditional k J) =
      expectation ($ᵗ CType) fun A ↦ expectation secrets (J A) := by
  simp only [hashed,Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext A
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  congr 1
  have hm : ∀ s ∈ Finset.univ, imageOf k A s ∈ Finset.univ := fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to (g := imageOf k A) hm]
  conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to (g := imageOf k A) hm]
  apply Finset.sum_congr rfl
  intro u _
  trans ∑ _s ∈ fiber k A u, conditional k J (A,u)
  · exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
  by_cases h : (fiber k A u).Nonempty
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_div_cancel₀ _ (show ((fiber k A u).card : ℝ) ≠ 0 from
      (Nat.cast_pos.mpr (Finset.card_pos.mpr h)).ne')
  change _ = ∑ s ∈ fiber k A u, J A s
  simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem conditional_range (J : CType → Secret k → ℝ) (h : ∀ A s, |J A s| ≤ 1)
    (p : Key) : |conditional k J p| ≤ 1 := by
  unfold conditional
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (fiber k p.1 p.2).card)]
  by_cases hz : (fiber k p.1 p.2).card = 0
  · simp [hz]
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)),one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := fiber k p.1 p.2) (fun s _ ↦ h p.1 s)

def query (f : Guess k) (H : HType) (E : AType) (e : Body k) (p : Key) (z : Body k) :=
  f (save (common k H E e p + (0,z)))

noncomputable def scoreAt (f : Guess k) (H : HType) (E : AType) (e : Body k)
    (p : Key) (z : Body k) : ℝ :=
  if imageOf k p.1 (query k f H E e p z) = p.2 then 1 else 0

noncomputable def score (f : Guess k) (H : HType) (E : AType) (e : Body k)
    (p : Key) :=
  (∑ s ∈ fiber k p.1 p.2, scoreAt k f H E e p (residual k s)) / (fiber k p.1 p.2).card

theorem score_eq (f : Guess k) (H : HType) (E : AType) (e : Body k) :
    score k f H E e = conditional k
      (fun A s ↦ scoreAt k f H E e (A,imageOf k A s) (residual k s)) := by
  funext p
  unfold score conditional
  apply congrArg (fun x : ℝ ↦ x / (fiber k p.1 p.2).card)
  apply Finset.sum_congr rfl
  intro s hs
  dsimp only
  rw [(Finset.mem_filter.mp hs).2]

theorem score_planted (f : Guess k) (H : HType) (E : AType) (e : Body k) :
    expectation (hashed (imageOf k)) (score k f H E e) =
      verifyRate k (predict k f H E e) := by
  rw [score_eq,conditional_law]
  simp only [verifyRate,predict_eq,scoreAt,imageOf,query,observe,variant,common,Prod.mk_add_mk,add_zero]

noncomputable def assisted (f : Guess k) :=
  average k fun H E e ↦ expectation ($ᵗ Key) (score k f H E e)

theorem assisted_close (f : Guess k) :
    |planted k f - assisted k f| ≤ targetLoss k + targetLoss k := by
  apply average_bound
  intro H E e
  rw [← score_planted]
  apply target_bound
  rw [score_eq]
  apply conditional_range
  intro A s
  unfold scoreAt
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
