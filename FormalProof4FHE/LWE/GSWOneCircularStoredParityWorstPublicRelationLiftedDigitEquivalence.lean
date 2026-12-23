import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitMass

/-! # Equivalence to dense recovery of certified short relations on supported batches -/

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

open Correction.Affine.Lossy (noise flood negligible_noise)
local notation "slope" => Prod.fst (Correction.Affine.genuine k)

noncomputable def certifiedRate (G : Algorithm k) :=
  expectation ($ᵗ HType) fun H ↦ expectation (seeds k) fun C ↦
    expectation Z fun E ↦ expectation err (mass k G H C E)

theorem certified_upper (G : Algorithm k) :
    certifiedRate k G ≤ packedRate k (aligned k (reader k G)) := by
  rw [packed_eq]
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro C
  apply Span.mono_E
  intro E
  exact Span.mono_E err (mass_le k G H C E)

theorem certified_lower (f : Guess k) (hk : 31 ≤ k) :
    packedRate k (aligned k f) ≤ certifiedRate k (complete k f) + ((1/2:ℝ)^k + loss k) := by
  rw [packed_eq]
  conv_rhs => rhs; rw [← expectation_const ($ᵗ HType) ((1/2:ℝ)^k + loss k)]
  rw [certifiedRate,← expectation_add]
  apply Span.mono_E
  intro H
  conv_rhs => rhs; rw [← expectation_const (seeds k) ((1/2:ℝ)^k + loss k)]
  rw [← expectation_add]
  apply Span.mono_E
  intro C
  conv_rhs => rhs; rw [← expectation_const Z ((1/2:ℝ)^k + loss k)]
  rw [← expectation_add]
  exact support_mono Z (fun E he ↦ average_bound k f H C E he hk)

theorem from_completion (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j))
    (hc : negligible (fun j ↦ ENNReal.ofReal (certifiedRate j (complete j (F j))))) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (transfer hl B F hf)
    (negligible_ofReal_add hc (negligible_ofReal_add
      DiscreteGaussianTail.half_pow_negligible loss_negligible)))
  filter_upwards [Filter.eventually_ge_atTop 31] with j hj
  exact ENNReal.ofReal_le_ofReal ((sub_le_iff_le_add.mp (le_abs_self _)).trans
    (add_le_add le_rfl (certified_lower j (F j) hj)))

theorem circular_iff_certified (hl : Hard size) :
    Circular ↔ ∀ (B : Polynomial ℕ) (G : ∀ j, Algorithm j),
      (∀ j, FitsAll j (G j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (certifiedRate j (G j))) := by
  have hn := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl
  rw [circular_iff_oneWay hn]
  constructor
  · intro ho B G hg
    let F (j : ℕ) := reader j (G j)
    have hf : ∀ j, Fits j (F j) (B.eval j) := fun j ↦ small j _ (hg j)
    refine negligible_of_le ?_ (negligible_ofReal_add (transfer hl B F hf) (ho B F hf))
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm]
    exact (certified_upper j _).trans (sub_le_iff_le_add.mp (le_abs_self _))
  intro h B F hf
  exact from_completion hl B F hf
    (h (cost B) (fun j ↦ complete j (F j)) (fun j ↦ complete_gates j _ B (hf j)))

theorem failure_iff_certified (hl : Hard size) :
    ¬Circular ↔ ∃ (B : Polynomial ℕ) (G : ∀ j, Algorithm j),
      (∀ j, FitsAll j (G j) (B.eval j)) ∧
      ¬negligible (fun j ↦ ENNReal.ofReal (success j (G j))) ∧
      ¬negligible (fun j ↦ ENNReal.ofReal (certifiedRate j (G j))) := by
  have hn := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl
  constructor
  · rw [circular_iff_oneWay hn]
    unfold OneWay
    simp only [not_forall,exists_prop]
    rintro ⟨B,F,hf,hs⟩
    refine ⟨cost B,fun j ↦ complete j (F j),fun j ↦ complete_gates j _ B (hf j),?_,?_⟩
    · exact fun h ↦ hs (negligible_of_le
        (fun j ↦ ENNReal.ofReal_le_ofReal (completeness j (F j))) h)
    exact fun h ↦ hs (from_completion hl B F hf h)
  rintro ⟨B,G,hg,_,hc⟩ h
  exact hc ((circular_iff_certified hl).mp h B G hg)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
