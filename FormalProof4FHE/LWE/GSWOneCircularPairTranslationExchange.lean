import FormalProof4FHE.LWE.GSWOneCircularMaskTranslateRankSecurity

/-! # Pointwise comparison by forcing two independent projections to agree -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairTranslation
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open HelperEntropy (resample)
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open Extrapolate (score)
open SimultaneousKeys (seeds generate)
open ZeroResponse (projected)
open OppositePlant (plant planted)
open PlantedMasks (delta)

/-! ## Two independent keys and an arbitrary translation of the compressed sample -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Rows" => Fin (dimension k) → HelperEntropy.Image k
local notation "Pmat" => HelperEntropy.Projection k
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)
local notation "offer" => ViewObserver k
local notation "idx" => atRoot k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "aux" => NativeAux.compressedView k

def law (hk : idx ≤ k) (t : Ks) (C : Rows) : ProbComp (Obs) := do
  let x ← seeds k
  let e ← Noise
  return generate k hk (Matrix.of C) x e t

noncomputable def read (z : Obs) (D : offer) (X : Obs) :=
  Pr[= true | D (save (X + z))].toReal

theorem unit (z : Obs) (D : offer) (X : Obs) : |read k z D X| ≤ 1 := by
  rw [read,abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one

noncomputable def response (hk : idx ≤ k) (t : Ks) (z : Obs) (D : offer) (C : Rows) :=
  expectation (law k hk t C) (read k z D)

theorem project (hk : idx ≤ k) (t : Ks) (z : Obs) (D : offer) (C : Rows) :
    response k hk t z D C = score (projected k hk t z (Matrix.of C)) D := by
  simp only [response,law,read,score,projected,SquaredBias.expectation_bind_nested,
    expectation_pure,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event]

theorem exchange (hk : idx ≤ k) (s t : Ks) (z : Obs) (C : Pmat) :
    projected k hk t z (plant k s t C) = projected k hk s z (plant k s t C) := by
  simp only [projected,SimultaneousKeys.generate,SimultaneousKeys.raw,planted k s t C]

noncomputable def diff (hk : idx ≤ k) (s t : Ks) (z : Obs) (D : offer) :=
  delta t s (response k hk t z D)

theorem exact_diff (hk : idx ≤ k) (s t : Ks) (z : Obs) (D : offer) :
    diff k hk s t z D =
      (𝔼 C, score (projected k hk s z (plant k s t C)) D) - score (aux hk t z) D := by
  rw [diff,MaskTranslateRank.reverse_delta,delta,ZeroResponse.average]
  simp_rw [project]
  exact congrArg₂ (· - ·) (Finset.expect_congr rfl fun C _ ↦ by
    change score (projected k hk t z (plant k s t (Matrix.of C))) D = _
    rw [exchange]
    rfl) rfl

end

/-! ## Comparing an individual difference to a translated score -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "Bound" => OppositePlant.Room k
local notation "Cap" => OppositePlant.allowance k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "idx" => atRoot k
local notation "pub" => publicSamples k
local notation "aux" => NativeAux.compressedView k
local notation "testLaw" => NativeHints.translated k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

/-- The choice of index may use both secrets, even when the observers depend on the first. -/
def Fits {J : Type} (D : Ks → J → offer) (m : ℕ) :=
  ∀ s j, Mixture S (D s j) m

noncomputable def gap (s : Ks) (z : Obs) (D : offer) :=
  score (testLaw s z) D - score idealView D

noncomputable def price (hk : idx ≤ k) (s t : Ks) (z : Obs) (D : offer) :=
  |gap k s z D - diff k hk s t z D|

noncomputable def fee (hk : idx ≤ k) (s : Ks) (z : Obs) (D : offer) :=
  |score (testLaw s z) D - score (aux hk s z) D|

noncomputable def move (hk : idx ≤ k) (s t : Ks) (z : Obs) (D : offer) :=
  |(𝔼 C, score (projected k hk s z (plant k s t C)) D) -
    𝔼 C, score (projected k hk s z C) D|

theorem costs (hk : idx ≤ k) (s t : Ks) (z : Obs) (D : offer) :
    price k hk s t z D ≤
      fee k hk s z D + move k hk s t z D + (fee k hk t z D + |gap k t z D|) := by
  rw [price,exact_diff,gap,sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · apply (abs_sub_le _ (score (aux hk s z) D) _).trans
    refine add_le_add le_rfl ?_
    rw [abs_sub_comm,ZeroResponse.average]
    exact le_rfl
  rw [abs_sub_comm]
  exact (abs_sub_le _ (score (testLaw t z) D) _).trans
    (add_le_add (abs_sub_comm _ _).le le_rfl)

variable {J : Type} [Fintype J]

theorem fits (hr : Bound) (hc : Fintype.card J ≤ 2^Cap) :
    2 * Fintype.card J ≤ NativeHints.budget k := by
  refine (Nat.mul_le_mul_left 2 hc).trans ?_
  rw [mul_comm,← pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  unfold OppositePlant.Room NativeAux.bits at hr
  unfold OppositePlant.allowance NativeAux.bits HelperEntropy.remaining
  omega

theorem plant_cost (hk : idx ≤ k) (hr : Bound) (hc : Fintype.card J ≤ 2^Cap)
    (z : Ks → J → Obs) (D : Ks → J → offer) (a : Ks → Ks → J) :
    (𝔼 s, 𝔼 t, move k hk s t (z s (a s t)) (D s (a s t))) ≤ Half := by
  let F := fun s j C ↦ score (projected k hk s (z s j) C) (D s j)
  have hp := FiberPlant.plant_bound k hr (L := Unit) (by simpa using hc)
    (fun _ ↦ ()) id (Equiv.refl (Ks)) a F (fun _ _ _ ↦ ZeroResponse.unit k _ _)
  simpa [resample,HelperEntropy.fiber,move,F] using hp

end

end FormalProof4FHE.LWE.GSWOneCircular.PairTranslation
