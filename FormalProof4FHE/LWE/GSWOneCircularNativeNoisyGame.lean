import FormalProof4FHE.LWE.GSWOneCircularNativeNoisyError

/-! # Two binary secrets and one noisy vector -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeNoisy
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

open NativePad (field field_level mark markBatch mark_stamp message atLevel
  encode freshAt fresh_eq plain avg_prod)
open LeftoverHash (binarySubsetSum)
open NativeBias (iid_average uniform_average)
open TFHE.NoiseBounds

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Mask" => PlantedMasks.Mask k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Δ" => NativePad.base k
local notation "thin" => ProbComp.sampleIID (count k) (narrow k)
local notation "iid" => ProbComp.sampleIID (count k) (fresh k)
local notation "Label" => Bits (dimension k) → Bits (dimension k)
local notation "target" => stamp (native k) (publicSamples k)
local notation "Kp" => Bits (length k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)

abbrev Sample := Obs × ((Cmat) × (V))
abbrev Test := Sample k → ProbComp Bool

/-- A batch with independent narrow body errors and helper marks under
s, next to n noisy LWE samples under t with offset Δ times x(s). -/
def fixed (η : V) (x : Label) : ProbComp (Sample k) := do
  let s ← $ᵗ Ks
  let t ← $ᵗ Kp
  let C ← $ᵗ (Cmat)
  let A ← $ᵗ Mask
  let e ← thin
  return (input k s t A e,C,hint k C t (x s) η)

def sample (x : Label) : ProbComp (Sample k) := do
  let η ← errors k
  fixed k η x

def test (d : offer) : Test k := fun p ↦ do
  let f ← iid
  d (save (convert k p.2.1 p.2.2 f p.1))

noncomputable def given (d : offer) (s x : Ks) (t : Kp) (C : Cmat) (η : V) :=
  𝔼 A : Mask, expectation thin fun e ↦
    Pr[= true | test k d (input k s t A e,C,hint k C t x η)].toReal

theorem score_fixed (d : offer) (x : Label) (η : V) :
    score (fixed k η x) (test k d) = 𝔼 s, 𝔼 t, 𝔼 C, given k d s (x s) t C η := by
  simp only [Extrapolate.score,fixed,bind_assoc,expectation_pure,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,given]

theorem score_eq (F : Test k) (x : Label) :
    score (sample k x) F = expectation (errors k) fun η ↦ score (fixed k η x) F := by
  simp only [Extrapolate.score,sample,bind_assoc,PartialSearch.event]

theorem trial_bound (hk : 6 ≤ k) (d : offer) (s x : Ks) (t : Kp) (C : Cmat)
    (η : V) (hη : η ∈ support (errors k)) (A : Mask) (e : Body) (he : e ∈ support thin) :
    |Pr[= true | test k d (input k s t A e,C,hint k C t x η)].toReal -
      freshAt k d s x (outputMask k C t x η A)| ≤ rate k := by
  let X := outputMask k C t x η A
  have hh := Affine.Lossy.flood (wideRadius k) (retries k) (overhead k)
    (binaryEmbed s ᵥ* X) (error k C t s x η e)
    (small k hk C t s x η (errors_bound k η hη) e he) (fun y ↦ d (save ((X,y) + target x)))
  simp only [test,freshAt,converted k hk,encode,← add_assoc]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans hh

theorem given_bound (hk : 6 ≤ k) (d : offer) (s x : Ks) (t : Kp) (C : Cmat)
    (η : V) (hη : η ∈ support (errors k)) :
    |given k d s x t C η - observe k d s x| ≤ rate k := by
  rw [fresh_eq,← Fintype.expect_equiv (outputMask k C t x η)
    (fun A ↦ freshAt k d s x (outputMask k C t x η A)) _ (fun _ ↦ rfl)]
  refine uniform_average _ _ fun A ↦ ?_
  rw [← expectation_const thin (freshAt k d s x (outputMask k C t x η A))]
  exact iid_average _ _ _ (trial_bound k hk d s x t C η hη A)

theorem comparison (hk : 6 ≤ k) (d : offer) (x : Label) :
    |score (sample k x) (test k d) - 𝔼 s, observe k d s (x s)| ≤ rate k := by
  rw [score_eq,← expectation_const (errors k) (𝔼 s, observe k d s (x s))]
  refine iid_average _ _ _ fun η hη ↦ ?_
  rw [score_fixed]
  refine uniform_average _ _ fun s ↦ ?_
  have h (t : Kp) : |(𝔼 C, given k d s (x s) t C η) - observe k d s (x s)| ≤ rate k := by
    rw [← Finset.expect_const (ι := (Cmat)) Finset.univ_nonempty (observe k d s (x s))]
    exact uniform_average _ _ fun C ↦ given_bound k hk d s (x s) t C η hη
  rw [← Finset.expect_const (ι := Kp) Finset.univ_nonempty (observe k d s (x s))]
  exact uniform_average _ _ h

noncomputable def gap (d : offer) :=
  |score (sample k id) (test k d) - score (sample k (plain k)) (test k d)|

theorem distance (hk : 6 ≤ k) (d : offer) :
    |gap k d - advantage (native k) N pub (fresh k) d| ≤ rate k + rate k := by
  rw [gap,NativeHints.advantage_eq,Finset.expect_sub_distrib]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (comparison k hk d id) (comparison k hk d (plain k)))

/-- Equivalence for the specified postprocessing only. This statement
uses the actual additive errors on both sides of the comparison. -/
theorem circular_iff : Circular ↔
    ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
      negligible (fun i ↦ ENNReal.ofReal (gap i (d i))) := by
  have he := negligible_ofReal_add rate_small rate_small
  constructor
  · intro h P d hd
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he (h P d hd))
    filter_upwards [eventually_ge_atTop 6] with i hi
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp
      (abs_le.mp (distance i hi (d i))).2)
  intro h P d hd
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he (h P d hd))
  filter_upwards [eventually_ge_atTop 6] with i hi
  have hx := distance i hi (d i)
  rw [abs_sub_comm] at hx
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (abs_le.mp hx).2)

end FormalProof4FHE.LWE.GSWOneCircular.NativeNoisy
