import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeApproximation

/-! # The squared residual on uniform matrices after dropping nearly full rank -/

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

def Thin (U : Spaces k) : Prop :=
  ∀ u, Module.finrank ℝ (U u) * 2^k ≤ Fintype.card (Secret k)

noncomputable def tailEnergy (f : Guess k) (U : Spaces k) :=
  contextMean k fun u ↦ powerOf k (remainder k (U u) (exactPanel k f u))

theorem context_le {F G : Context k → ℝ} (h : ∀ u, F u ≤ G u) :
    contextMean k F ≤ contextMean k G :=
  Span.mono_E _ fun H ↦ Span.mono_E _ fun E ↦ Span.mono_E _ fun e ↦
    Span.mono_E _ fun s ↦ h (H,E,e,s)

theorem tail_le (f : Guess k) (U : Spaces k) :
    tailEnergy k f U ≤ paired k (rightAnswer k f) := by
  rw [exact_mean]
  apply context_le
  intro u
  have h := error_power k (exactPanel k f u) (U u) 0
    (fun C ↦ by change (0 : SpaceV) ∈ U u; exact Submodule.zero_mem _)
  rw [sub_zero,supported_power k _ _ (exact_bit k f u) (exact_support k f u)] at h
  exact h

theorem projection_expense (f : Guess k) (U : Spaces k) (h : Thin k U) :
    expense k f (fun u ↦ projected k (U u) (exactPanel k f u)) ≤
      (1/2:ℝ)^k + tailEnergy k f U := by
  have ha : contextMean k (fun _ ↦ (1/2:ℝ)^k) = (1/2:ℝ)^k := by
    simp only [contextMean,average,expectation_const]
  have he (F G : Context k → ℝ) : contextMean k F + contextMean k G =
      contextMean k (fun u ↦ F u + G u) := by
    simp only [contextMean,average,expectation_add]
  rw [← ha,tailEnergy,he]
  apply context_le
  intro u
  refine add_le_add ?_ le_rfl
  have hs : panelSpace k (projected k (U u) (exactPanel k f u)) ≤ U u := by
    apply Submodule.span_le.mpr
    rintro _ ⟨C,rfl⟩
    exact ((U u).orthogonalProjectionOnto (profile k (exactPanel k f u) C)).property
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  unfold panelRank
  exact_mod_cast (Nat.mul_le_mul_right (2^k) (Submodule.finrank_mono hs)).trans (h u)

theorem paired_of_approximation (F : ∀ j, Guess j) (A : ∀ j, Approximation j)
    (h : negligible (fun j ↦ ENNReal.ofReal (expense j (F j) (A j)))) :
    negligible (fun j ↦ ENNReal.ofReal (paired j (rightAnswer j (F j)))) := by
  have h2 := negligible_ofReal_add h h
  have h4 := negligible_ofReal_add h2 h2
  refine negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (le_abs_self _))
    (SearchFiber.decay_of_square _ (fun j ↦ abs_nonneg (paired j (rightAnswer j (F j)))) ?_)
  refine negligible_of_le ?_ (negligible_ofReal_add h4 h4)
  intro j
  rw [sq_abs]
  exact ENNReal.ofReal_le_ofReal ((expense_bound j _ (A j)).trans_eq (by ring))

theorem circular_iff_tail (hl : Hard size) (U : ∀ j, Guess j → Spaces j)
    (hu : ∀ j f, Thin j (U j f)) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (tailEnergy j (F j) (U j (F j)))) := by
  rw [circular_iff_paired hl]
  constructor
  · intro h B F hf
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (tail_le j _ _)) (h B F hf)
  intro h B F hf
  apply paired_of_approximation F (fun j u ↦ projected j (U j (F j) u) (exactPanel j (F j) u))
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (projection_expense j _ _ (hu j _)))
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible (h B F hf))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
