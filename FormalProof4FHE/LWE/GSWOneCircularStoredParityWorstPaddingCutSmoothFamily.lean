import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSmoothBands

/-! # A simultaneous two-interval consequence for every polynomial width -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.MaskCell.Block (Dimension.raise_dimension)

noncomputable def bandLoss (r b : ℕ) (S : Finset (Fin N)) (f : System k → Secret k) :=
  expectation ($ᵗ Secret k) (fun s ↦ 𝔼 A, expectation (boxLaw k r) (fun x ↦
    flag (¬ twoBands k b S f s A (unpackBox k x))))

theorem band_loss_bound (hk : 1 ≤ k) (r b : ℕ) (S : Finset (Fin N))
    (f : System k → Secret k) :
    bandLoss k r b S f ≤ changeLoss k r b f (fun _ ↦ S) (fun _ ↦ f)
      (fun i ↦ internalMove k S (band k b i)) := by
  apply Span.mono_E
  intro s
  apply Finset.expect_le_expect
  intro A _
  apply Span.mono_E
  intro x
  unfold flag
  split
  · rename_i h
    rw [ite_eq_left (mt (two_bands_of_change k hk b S f s A _) h)]
  split <;> norm_num

theorem bands_of_failure {dim : ℕ → ℕ} (hfit : ∀ i, dim i ≤ dimension i)
    (hl : Hard dim) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ B : Polynomial ℕ, ∃ ε : ℕ → ℝ,
      negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∃ f : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ f X o} (J.eval i)) ∧
        ∀ S : Finset (Fin (dimension i)), 0 < dim i → 2*dim i ≤ S.card →
          bandLoss i ((smoothRadius B).eval i) (B.eval i) S f ≤ ε i := by
  obtain ⟨J,δ,hδ,h⟩ := equations_of_failure (Dimension.raise_dimension hfit hl) hn
  refine ⟨J,fun B ↦ ?_⟩
  obtain ⟨ε,hε,hs⟩ := smooth_menu hl J (2*B+1)
  refine ⟨_,negligible_ofReal_add hδ hε,?_⟩
  apply ((h (smoothRadius B+B)).and_eventually (hs.and (eventually_ge_atTop 1))).mono
  rintro i ⟨⟨f,hf,hr,_⟩,hi',hk⟩
  rw [Polynomial.eval_add] at hr
  have hm : (2*B+1).eval i = 2*B.eval i+1 := by
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one]
  rw [hm] at hi'
  refine ⟨f,hf,?_⟩
  intro S hd hu
  refine (band_loss_bound i hk _ _ S f).trans ((hi' _ _ f _ _ _ (radius_fits i B)
    ⟨hd,fun j ↦ ⟨hu,band_small i S _ j,hf⟩⟩).trans (add_le_add hr le_rfl))

theorem circular_of_band_loss {dim : ℕ → ℕ} (hfit : ∀ i, dim i ≤ dimension i)
    (hl : Hard dim)
    (h : ∀ J : Polynomial ℕ, ∃ B R : Polynomial ℕ,
      ∀ᶠ i in atTop, ∀ f : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ f X o} (J.eval i)) →
        ∃ S : Finset (Fin (dimension i)), 0 < dim i ∧ 2*dim i ≤ S.card ∧
          1 ≤ ((R.eval i : ℕ):ℝ) * bandLoss i ((smoothRadius B).eval i) (B.eval i) S f) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := bands_of_failure hfit hl hn
  obtain ⟨B,R,hR⟩ := h J
  obtain ⟨ε,hε,hs⟩ := hJ B
  obtain ⟨i,⟨f,hf,hr⟩,ht,he⟩ := (hs.and_eventually
    (hR.and (eventually_small (scaled R hε)))).exists
  obtain ⟨S,hd,hv,ha⟩ := ht f hf
  exact he.not_ge (ha.trans (mul_le_mul_of_nonneg_left (hr S hd hv) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
