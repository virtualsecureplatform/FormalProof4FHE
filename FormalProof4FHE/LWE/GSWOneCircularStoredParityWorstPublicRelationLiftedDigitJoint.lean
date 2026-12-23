import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitReader

/-! # A valid witness rarely agrees in its secret parities with a high-digit resampling -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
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

open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)

noncomputable def alter (X : Batch k) (y : Body k) : Batch k :=
  X + (0,shift k (active k) y)

def result (G : Algorithm k) (X : Batch k) := bitsOf k (G (table k X))

noncomputable def good (G : Algorithm k) (X : Batch k) : ℝ :=
  if validVec k (table k X) (G (table k X)) then 1 else 0

noncomputable def agree (G H : Algorithm k) (X : Batch k) (y : Body k) : ℝ :=
  if result k G X = result k H (alter k X y) then good k G X else 0

noncomputable def joint (G H : Algorithm k) :=
  expectation ($ᵗ Secret k) fun s ↦ expectation (freshKey s) fun X ↦
    expectation ($ᵗ Body k) (agree k G H X)

theorem original (G : Algorithm k) : success k G =
    expectation ($ᵗ Secret k) fun s ↦ expectation (freshKey s) (good k G) := by
  rw [success,distribution,expectation_map,expectation_congr_evalDist (real_normalized _ _ _ _),
    Span.bind_E]
  simp only [Span.bind_E,expectation_pure,encode,raw,readView_storeTranscript]
  rfl

theorem reward_eq (H : Algorithm k) (y : Body k) :
    payoff k (reader k H) (shift k (active k) y) =
      expectation ($ᵗ Secret k) fun s ↦ expectation (freshKey s) fun X ↦
        if result k H (alter k X y) = s then (1:ℝ) else 0 := by
  simp only [payoff,source,Pair.instanceDraw,Span.bind_E,reward,actual,reader,encode,raw,
    readView_storeTranscript,alter,result,fixedRealView,GSWBinaryRandomization.realView,
    expectation_pure,Prod.mk_add_mk,add_zero]
  apply congrArg (expectation _)
  funext s
  apply congrArg (expectation _)
  funext A
  apply congrArg (expectation _)
  funext e
  congr 5
  refine Prod.ext rfl ?_
  change binaryEmbed s ᵥ* A + e + (StoredParity.signal (native k) pub s +
    shift k (active k) y) = binaryEmbed s ᵥ* A + StoredParity.signal (native k) pub s +
      e + shift k (active k) y
  abel

theorem point (G H : Algorithm k) (s : Secret k) (X : Batch k) (y : Body k) :
    agree k G H X y ≤ (if result k H (alter k X y) = s then (1:ℝ) else 0) +
      if ¬uniqueSigns k s X then 1 else 0 := by
  unfold agree good
  by_cases hu : uniqueSigns k s X
  · by_cases hv : validVec k (table k X) (G (table k X))
    · have h : result k G X = s := exact_bits k s X _ hu hv
      simp [h,hu,hv,eq_comm]
    simp [hv,hu]
    split <;> norm_num
  simp only [ite_eq_left hu]
  split_ifs <;> norm_num

theorem joint_bound (hk : 3 ≤ k) (G H : Algorithm k) :
    joint k G H ≤ Correction.Affine.Digits.rate k (reader k H) (active k) (cross k) +
      ((1/2:ℝ)^k + (1/2:ℝ)^k) := by
  rw [Correction.Affine.Digits.mean]
  simp_rw [reward_eq]
  rw [swap]
  conv_rhs => rhs; rw [← expectation_const ($ᵗ Secret k) ((1/2:ℝ)^k + (1/2:ℝ)^k)]
  rw [← expectation_add]
  apply Span.mono_E
  intro s
  rw [swap ($ᵗ Body k) (freshKey s)]
  refine le_trans ?_ (add_le_add le_rfl (unique_bound k hk s))
  rw [← expectation_add]
  apply Span.mono_E
  intro X
  conv_rhs => rhs; rw [← expectation_const ($ᵗ Body k) (if ¬uniqueSigns k s X then (1:ℝ) else 0)]
  rw [← expectation_add]
  exact Span.mono_E _ (point k G H s X)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
