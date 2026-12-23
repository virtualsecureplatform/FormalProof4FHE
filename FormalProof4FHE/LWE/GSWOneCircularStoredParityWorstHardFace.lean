import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFaceGap

/-! # One hard face for each circuit in any prescribed layout -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWBinaryRandomization (transformTranscript)
open Correction.Affine (Secret)
open scoped Classical


open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction
open Correction.Affine (Body)
open Correction.Affine.Rigidity.Public (verify)
open IntervalCover.Circuit.Gates.Validation (checkPoly check_eval deterministic)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (point_mix)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)


local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)

variable {r : ℕ → ℕ} (e : LayoutAt r k)
local notation "Ext" => Masks (modulus k) (dimension k - r k) M
local notation "L" => HalfAt r k


open Correction.Affine.Rigidity.Public (verified circular_iff_verified)

noncomputable def faceMean (b : Bits (dimension k - r k)) :=
  𝔼 B, 𝔼 s, faceValue k f e b B s

theorem face_mean_eq (b : Bits (dimension k - r k)) :
    faceMean k f e b = 𝔼 s, acceptsAt k f (Restriction.join e Bool (s,b)) := by
  unfold faceMean
  rw [Finset.expect_comm]
  simp_rw [full_face]

theorem average_face : verified k f = 𝔼 b, faceMean k f e b := by
  have hh : verified k f = 𝔼 t, acceptsAt k f t := by
    rw [verified,expectation_congr_evalDist (real_normalized g N PP (fresh k)),
      Span.bind_E,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    apply Finset.expect_congr rfl
    intro t _
    rw [Span.bind_E,acceptsAt,Extrapolate.score,PartialSearch.event]
    apply congrArg (expectation _)
    funext x
    simp only [expectation_pure,liftObserver,validator]
    by_cases h : verify k f (save x) <;> simp [h,probOutput_pure]
  rw [hh,← Fintype.expect_equiv (Restriction.join e Bool)
    (fun x ↦ acceptsAt k f (Restriction.join e Bool x)) (acceptsAt k f) (fun _ ↦ rfl)]
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  simp_rw [face_mean_eq]

theorem min_score_le (b : Bits (dimension k - r k)) :
    ∃ t, score k f t ≤ faceMean k f e b := by
  obtain ⟨t,_,ht⟩ := Finset.exists_min_image Finset.univ (score k f) Finset.univ_nonempty
  refine ⟨t,?_⟩
  rw [face_mean_eq]
  apply Finset.le_expect Finset.univ_nonempty
  exact fun s _ ↦ (ht _ (Finset.mem_univ _)).trans (score_le_accepts k f _)

def HardFace (E : ∀ j, LayoutAt r j) : Prop :=
  ∀ (P : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (P.eval j)) →
    ∃ b : ∀ j, Bits (dimension j - r j),
      negligible (fun j ↦ ENNReal.ofReal (faceMean j (F j) (E j) (b j)))

theorem circular_iff_face (hl : Hard dimension) (E : ∀ j, LayoutAt r j) :
    Circular ↔ HardFace E := by
  constructor
  · intro hc P F hf
    have hn := (circular_iff_verified hl).mp hc P F hf
    choose b _ hb using fun j ↦ Finset.exists_min_image Finset.univ
      (faceMean j (F j) (E j)) Finset.univ_nonempty
    refine ⟨b,negligible_of_le ?_ hn⟩
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [average_face j (F j) (E j)]
    exact Finset.le_expect Finset.univ_nonempty (hb j)
  intro h
  apply (circular_iff hl).mpr
  intro P F hf
  obtain ⟨b,hb⟩ := h P F hf
  choose t ht using fun j ↦ min_score_le j (F j) (E j) (b j)
  exact ⟨t,negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (ht j)) hb⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
