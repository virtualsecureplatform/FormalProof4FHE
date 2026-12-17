import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixBallBudget

/-! # Adaptive omissions from a secret-dependent block of controls -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)

open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim

open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (s : Secret k) (C : Seed k) (m : ℕ)
variable (G : Secret k → Response k)

open IntervalCover.Circuit.Gates.Validation (interval select)
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
open Fragile (distance)
local notation "w" => width k
variable (d : ℕ)

variable (J : Secret k → Finset (Secret k))
variable (Q : Polynomial ℕ)
variable (U : Secret k → Groups (dimension k))
variable (a : ℕ)

def stablePart (A : Table k) (e : Body k) : Prop :=
  distance k (onActual k f s A e) s ≤ a ∧
    ∃ V : Groups N, V ⊆ U s ∧ 2^((U s).card - V.card) ≤ Q.eval k ∧
      ∀ T : Groups N, T ⊆ V →
        distance k (f (skewView k s A e (guessAt s T))) (onActual k f s A e) ≤ d

theorem stable_persists (A : Table k) (e : Body k)
    (h : stablePart k f s d Q U a A e) :
    persists k f s d (blockChoices k U) Q a A e := by
  obtain ⟨ha,V,hv,hq,ht⟩ := h
  refine ⟨ha,?_⟩
  have hc : V.powerset.image (guessAt s) ⊆
      (blockChoices k U s).filter (fun u ↦
        distance k (f (skewView k s A e u)) (onActual k f s A e) ≤ d) := by
    intro u hu
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hu
    have h' := Finset.mem_powerset.mp hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨T,Finset.mem_powerset.mpr (h'.trans hv),rfl⟩,ht T h'⟩
  have hn := Finset.card_le_card hc
  rw [Finset.card_image_of_injective _ (guessAt s).injective,Finset.card_powerset] at hn
  refine le_trans ?_ (Nat.mul_le_mul hq hn)
  rw [choices_card,← pow_add,Nat.sub_add_cancel (Finset.card_le_card hv)]

noncomputable def stableRate :=
  expectation secrets fun t ↦ expectation ($ᵗ AType) fun A ↦ expectation err fun e ↦
    if stablePart k f t d Q U a A e then (1:ℝ) else 0

theorem stable_secure (hl : Hard size) (B : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j))
    (r h : ℕ → ℕ) (V : ∀ j, Secret j → Groups (dimension j))
    (hr : ∀ᶠ j in Filter.atTop, r j + h j ≤ size j)
    (hv : ∀ᶠ j in Filter.atTop, ∀ t, needed j ≤ (V j t).card) :
    negligible (fun j ↦ ENNReal.ofReal (stableRate j (F j) (r j) Q (V j) (h j))) := by
  have ht := persists_secure Q hl B F hf r h (fun j ↦ blockChoices j (V j)) (by
    filter_upwards [hr,hv,Filter.eventually_ge_atTop 3] with j hj hj' hk
    exact fun t ↦ choices_budget j t _ _ hk hj (hj' t))
  refine negligible_of_le ?_ ht
  intro j
  apply ENNReal.ofReal_le_ofReal
  unfold stableRate persistsRate
  apply Span.mono_E
  intro t
  apply Span.mono_E
  intro A
  apply Span.mono_E
  intro e
  split
  next he => rw [ite_eq_left (stable_persists j _ _ _ _ _ _ _ _ he)]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
