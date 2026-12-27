import FormalProof4FHE.LWE.GSWOneCircularResponseEnergyTest

/-! # The conditional variance as a decision on the full response difference -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseEnergy
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

open DifferenceLaw (response freshPair)
open IntervalCover.Circuit.Gates.Decode (queryPoly query_eval)

/-! ## The conditional mean square as a test of a fresh difference -/

section

variable (k : ℕ)
local notation "K" => Bits (dimension k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "tape" => ProbComp.sampleIID (count k) (fresh k)
local notation "unif" => ($ᵗ (HelperEntropy.Observation k))
local notation "offer" => ViewObserver k

theorem right_scalar {I : Type} [Fintype I] (μ : ProbComp I) (f : I → ℝ) (c : ℝ) :
    (expectation μ fun i ↦ f i * c) = expectation μ f * c := by
  simp_rw [mul_comm _ c,expectation_const_mul]

noncomputable def point (d : offer) (A : Mask) (s : K) (w : Body) :=
  expectation tape fun e ↦ rate k d A (signal k s A e+w)

noncomputable def average (d : offer) (A : Mask) (w : Body) :=
  𝔼 s, point k d A s w

noncomputable def baseline (d : offer) (A : Mask) := 𝔼 y, rate k d A y

/-- Conditional bias after adding a response vector, at a fixed full mask. -/
noncomputable def bias (d : offer) (A : Mask) (w : Body) := average k d A w - baseline k d A

theorem reindex (d : offer) (A : Mask) (s r : K) :
    (𝔼 w, expectation tape fun g ↦ expectation tape fun e ↦
      rate k d A (signal k s A e - signal k r A g + w) * rate k d A w) =
    𝔼 w, point k d A s w * point k d A r w := by
  calc
    _ = 𝔼 w, expectation tape fun g ↦ expectation tape fun e ↦
        rate k d A (signal k s A e + w) * rate k d A (signal k r A g + w) := by
      simp only [← HelperEntropy.exchange]
      refine congrArg (expectation _) ?_
      funext g
      refine congrArg (expectation _) ?_
      funext e
      symm
      refine Fintype.expect_equiv (Equiv.addLeft (signal k r A g)) _ _ fun w ↦ ?_
      change _ = rate k d A (_ - _ + (signal k r A g + w)) * rate k d A (signal k r A g + w)
      rw [← add_assoc,sub_add_cancel]
    _ = _ := by simp only [right_scalar,expectation_const_mul,point]

theorem second (d : offer) :
    (𝔼 w, 𝔼 s, 𝔼 r, score (freshPair k s r) (test k d w)) =
      𝔼 A, 𝔼 w, (average k d A w)^2 := by
  simp only [real_rate]
  simp_rw [Finset.expect_comm (s := (Finset.univ : Finset K)) (t := (Finset.univ : Finset Mask))]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  simp_rw [Finset.expect_comm (s := (Finset.univ : Finset (Body))) (t := (Finset.univ : Finset K))]
  simp_rw [reindex k d A]
  simp_rw [Finset.expect_comm (s := (Finset.univ : Finset K)) (t := (Finset.univ : Finset (Body)))]
  simp only [← Finset.mul_expect,← Finset.expect_mul,average,sq]

theorem fair (d : offer) :
    (𝔼 w, score unif (test k d w)) = 𝔼 A, (baseline k d A)^2 := by
  simp only [uniform_rate]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  have he (w : Body) : (𝔼 y, rate k d A (y+w)) = baseline k d A :=
    Fintype.expect_equiv (Equiv.addRight w) _ _ fun _ ↦ rfl
  simp only [← Finset.expect_mul,he,← Finset.mul_expect,sq,baseline]

theorem centered (d : offer) (A : Mask) :
    (𝔼 w, average k d A w) = baseline k d A := by
  have ht (v : Body) : (𝔼 w, rate k d A (v+w)) = baseline k d A :=
    Fintype.expect_equiv (Equiv.addLeft v) _ _ fun _ ↦ rfl
  unfold average
  rw [Finset.expect_comm]
  simp only [point,← HelperEntropy.exchange,ht,expectation_const,Finset.expect_const
    Finset.univ_nonempty]

end

/-! ## A negligible second moment for every efficient stored-view test -/

section

variable (k : ℕ)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "unif" => ($ᵗ (HelperEntropy.Observation k))
local notation "offer" => ViewObserver k

noncomputable def energy (d : offer) := 𝔼 A, 𝔼 w, (bias k d A w)^2

theorem variance (d : offer) (A : Mask) :
    (𝔼 w, (bias k d A w)^2) = (𝔼 w, (average k d A w)^2) - (baseline k d A)^2 := by
  simp only [bias,sub_sq,Finset.expect_add_distrib,Finset.expect_sub_distrib,
    ← Finset.expect_mul,← Finset.mul_expect,centered,Finset.expect_const Finset.univ_nonempty]
  ring

theorem identity (d : offer) :
    energy k d = 𝔼 w, ((𝔼 s, 𝔼 r, score (freshPair k s r) (test k d w)) -
      score unif (test k d w)) := by
  rw [Finset.expect_sub_distrib,second,fair]
  simp only [energy,variance,Finset.expect_sub_distrib]

theorem bounded (d : offer) (w : Body) :
    (𝔼 s, 𝔼 r, score (freshPair k s r) (test k d w)) - score unif (test k d w) ≤
    𝔼 s, 𝔼 r, |score (freshPair k s r) (test k d w) - score unif (test k d w)| := by
  refine le_trans ?_ (Finset.expect_le_expect (fun s _ ↦ Finset.expect_le_expect
    (fun r _ ↦ le_abs_self (score (freshPair k s r) (test k d w) - score unif (test k d w)))))
  simp only [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,le_refl]

/-- No restriction on which mask or response coordinates the circuit reads. -/
theorem secure (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ d : ViewObserver i, Mixture (StoredParity.Circuit.wires i) d (P.eval i) →
        energy i d ≤ ε i := by
  obtain ⟨ε,he,h⟩ := DifferenceLaw.direct hl (budget P)
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro d hd
  rw [identity]
  exact Finset.expect_le Finset.univ_nonempty fun w _ ↦
    (bounded i d w).trans (hi (test i d w) (compiled i d P hd w))

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseEnergy
