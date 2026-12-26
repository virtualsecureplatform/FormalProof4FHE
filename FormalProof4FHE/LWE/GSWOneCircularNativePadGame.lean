import FormalProof4FHE.LWE.GSWOneCircularNativePadNoise

/-! # An equivalent comparison on a single linear hint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePad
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

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "iid" => ProbComp.sampleIID (count k) (fresh k)
local notation "thin" => ProbComp.sampleIID (count k) (narrow k)
local notation "Kp" => Bits (length k)
local notation "Vec" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Low" => Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (base k))

local notation "Label" => Bits (dimension k) → Bits (dimension k)
local notation "target" => stamp (native k) (publicSamples k)

open NativeBias (uniform_average iid_average)

abbrev Sample := Obs × ((Cmat) × (Vec))
abbrev Test := Sample k → ProbComp Bool

/-- Both compared laws use independent uniform s, t and C. The first
component has the same joint law with s and t in both experiments. -/
def sample (x : Label) : ProbComp (Sample k) := do
  let s ← $ᵗ Ks
  let t ← $ᵗ Kp
  let C ← $ᵗ (Cmat)
  let A ← $ᵗ Mask
  let e ← thin
  return (input k s t A e,C,hint k C t (x s))

def trial (d : offer) (Y : Obs) (C : Cmat) (h : Vec) (L : Low) : ProbComp Bool := do
  let f ← iid
  d (save (convert k C h L f Y))

def test (d : offer) : Test k := fun p ↦ do
  let L ← $ᵗ Low
  trial k d p.1 p.2.1 p.2.2 L

noncomputable def given (d : offer) (s x : Ks) (t : Kp) (C : Cmat) :=
  𝔼 A : Mask, expectation thin fun e ↦ 𝔼 L : Low,
    Pr[= true | trial k d (input k s t A e) C (hint k C t x) L].toReal

theorem score_eq (d : offer) (x : Label) :
    score (sample k x) (test k d) = 𝔼 s, 𝔼 t, 𝔼 C, given k d s (x s) t C := by
  simp only [Extrapolate.score,sample,test,bind_assoc,expectation_pure,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,given]

noncomputable def freshAt (d : offer) (s x : Ks) (A : Mask) :=
  Pr[= true | iid >>= fun f ↦ d (save (encode k s A f + target x))].toReal

theorem fresh_eq (d : offer) (s x : Ks) :
    observe k d s x = 𝔼 A, freshAt k d s x A := by
  rw [NativeHints.as_message]
  simp only [Extrapolate.score,NativeHints.translated,Tangent.Twin.fixed,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,expectation_pure,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,freshAt,encode]

theorem trial_bound_of_small (hk : 4 ≤ k) (d : offer) (s x : Ks) (t : Kp) (C : Cmat)
    (A : Mask) (e : Body) (L : Low)
    (hs : ∀ c, (LatticeCrypto.centeredRepr (error k C s x e L c)).natAbs ≤ overhead k) :
    |Pr[= true | trial k d (input k s t A e) C (hint k C t x) L].toReal -
      freshAt k d s x (outputMask k C x A L)| ≤ rate k := by
  let X := outputMask k C x A L
  have hh := Affine.Lossy.flood (wideRadius k) (retries k) (overhead k)
    (binaryEmbed s ᵥ* X) (error k C s x e L) hs
    (fun y ↦ d (save ((X,y) + target x)))
  simp only [trial,freshAt,converted k (by omega : 1 ≤ k),encode,← add_assoc]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans hh

theorem trial_bound (hk : 4 ≤ k) (d : offer) (s x : Ks) (t : Kp) (C : Cmat)
    (A : Mask) (e : Body) (he : e ∈ support thin) (L : Low) :
    |Pr[= true | trial k d (input k s t A e) C (hint k C t x) L].toReal -
      freshAt k d s x (outputMask k C x A L)| ≤ rate k := by
  exact trial_bound_of_small k hk d s x t C A e L (small k hk C s x e he L)

theorem given_bound (hk : 4 ≤ k) (d : offer) (s x : Ks) (t : Kp) (C : Cmat) :
    |given k d s x t C - observe k d s x| ≤ rate k := by
  rw [fresh_eq,← output_uniform k (by omega) C x]
  refine uniform_average _ _ fun A ↦ ?_
  rw [← expectation_const thin (𝔼 L, freshAt k d s x (outputMask k C x A L))]
  exact iid_average _ _ _ fun e he ↦ uniform_average _ _ (trial_bound k hk d s x t C A e he)

theorem comparison (hk : 4 ≤ k) (d : offer) (x : Label) :
    |score (sample k x) (test k d) - 𝔼 s, observe k d s (x s)| ≤ rate k := by
  rw [score_eq]
  refine uniform_average _ _ fun s ↦ ?_
  have h (t : Kp) : |(𝔼 C, given k d s (x s) t C) - observe k d s (x s)| ≤ rate k := by
    rw [← Finset.expect_const (ι := (Cmat)) Finset.univ_nonempty (observe k d s (x s))]
    exact uniform_average _ _ (given_bound k hk d s (x s) t)
  rw [← Finset.expect_const (ι := Kp) Finset.univ_nonempty (observe k d s (x s))]
  exact uniform_average _ _ h

end

/-! ## An equivalent joint comparison and a bounded-label theorem -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "a" => depth k

def plain (i : ℕ) : Bits (dimension i) → Bits (dimension i) := fun _ ↦ blank i

noncomputable def gap (d : offer) :=
  |score (sample k id) (test k d) - score (sample k (plain k)) (test k d)|

theorem distance (hk : 4 ≤ k) (d : offer) :
    |gap k d - advantage (native k) N pub (fresh k) d| ≤ rate k + rate k := by
  rw [gap,NativeHints.advantage_eq,Finset.expect_sub_distrib]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (comparison k hk d id) (comparison k hk d (plain k)))

/-- Equivalence for the specified postprocessing only. This does not
assume that adding the secret to the hint preserves pseudorandomness. -/
theorem circular_iff : Circular ↔
    ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
      negligible (fun i ↦ ENNReal.ofReal (gap i (d i))) := by
  have he := negligible_ofReal_add rate_small rate_small
  constructor
  · intro h P d hd
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he (h P d hd))
    filter_upwards [eventually_ge_atTop 4] with i hi
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp
      (abs_le.mp (distance i hi (d i))).2)
  intro h P d hd
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he (h P d hd))
  filter_upwards [eventually_ge_atTop 4] with i hi
  have hx := distance i hi (d i)
  rw [abs_sub_comm] at hx
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (abs_le.mp hx).2)

/-- When a small label selects the additive offset in the hash, the
comparison is a theorem under native binary LWE. -/
theorem labeled (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i) (hd : Small d P)
    (x y : ∀ i, Bits (dimension i) → Bits (dimension i))
    (h : ∀ᶠ i in atTop, ∃ (L : Type) (hL : Fintype L),
      2 * @Fintype.card L hL ≤ NativeHints.budget i ∧
      ∃ (z : Bits (dimension i) → L) (u v : L → Bits (dimension i)),
        x i = u ∘ z ∧ y i = v ∘ z) :
    negligible (fun i ↦ ENNReal.ofReal |score (sample i (x i)) (test i (d i)) -
      score (sample i (y i)) (test i (d i))|) := by
  obtain ⟨ε,hε,ht⟩ := NativeHints.fresh_messages hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add rate_small rate_small) hε)
  filter_upwards [h,ht,eventually_ge_atTop 4] with i hi hh hk
  obtain ⟨L,hL,hm,z,u,v,hu,hv⟩ := hi
  apply ENNReal.ofReal_le_ofReal
  have hc := comparison i hk (d i) (x i)
  have hb := comparison i hk (d i) (y i)
  let ref := fun (w : Bits (dimension i) → Bits (dimension i)) ↦ 𝔼 s, observe i (d i) s (w s)
  have hf : |ref (x i) - ref (y i)| ≤ ε i := by
    rw [hu,hv,show ref (u ∘ z) - ref (v ∘ z) =
      𝔼 s, (observe i (d i) s (u (z s)) - observe i (d i) s (v (z s))) from
        (Finset.expect_sub_distrib _ _ _).symm]
    exact (Finset.abs_expect_le _ _).trans (hh L hm z u v (fun _ ↦ d i) (fun _ ↦ hd i))
  refine le_trans ?_ (add_le_add le_rfl hf)
  apply sub_le_iff_le_add.mp
  refine le_trans (le_abs_self _) ((abs_abs_sub_abs_le _ _).trans ?_)
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hc hb)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePad
