import FormalProof4FHE.LWE.GSWOneCircularSourceRankSelection

/-! # Security for arbitrary offsets on an injectively encoded secret -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SourceRank
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open RelativeMask (move localTest preserve Approx)
open RowAverages (profile)
open RowResponse (blend difference)

/-! ## Using a stored observer on the binary auxiliary sample -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "testLaw" => NativeHints.translated k

local notation "Y" => Affine.Body k

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Move" => Fin (dimension k) → G

local notation "sample" => BinaryAux.draw k

def Close (d : ℕ) (D : offer) (ε : ℝ) := ∀ (s : Ks) (z : Obs),
  |score (testLaw s z) D - score (compressedView k d s z) D| ≤ ε

noncomputable def averaged (d : ℕ) (H : G →+ Y) (D : offer) (s : Ks) (z : Obs) (u : G) :=
  𝔼 A, score (compressedView k d s (z + move k H A (u + binarySubsetSum A s))) D

theorem replacement (d : ℕ) (H : G →+ Y) (D : offer) {ε : ℝ} (hc : Close k d D ε)
    (s : Ks) (z : Obs) (u : G) :
    |score (testLaw s (z + (0,H u))) D - averaged k d H D s z u| ≤ ε := by
  let V := fun A : Move ↦ z + move k H A (u + binarySubsetSum A s)
  have hb : (𝔼 A, |score (testLaw s (V A)) D - score (compressedView k d s (V A)) D|) ≤ ε :=
    Finset.expect_le Finset.univ_nonempty fun A _ ↦ hc s (V A)
  refine le_trans ?_ hb
  refine le_trans ?_ (Finset.abs_expect_le _ _)
  simp only [V,preserve,averaged,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
    le_refl]

theorem draw (d : ℕ) (H : G →+ Y) (D : offer) (s : Ks) (z : Obs) (u : G) :
    averaged k d H D s z u = expectation (sample d)
      (fun X ↦ profile (localTest k H D (X s + z)) s u) := by
  simp only [averaged,compressedView,score,localTest,profile,test,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,PartialSearch.event,expectation_pure,add_assoc]
  simp only [expectation,Finset.expect_sum_comm,← Finset.mul_expect]

local notation "Card" d:arg => (Fintype.card (BinaryAux.Image k d) : ℝ)
local notation "cost" d:arg r:arg t:arg => Real.sqrt (Card d * (4 * ((r+1:ℕ):ℝ) / 2^t))

theorem estimate (d : ℕ) (H : G →+ Y) (D : offer) {r : ℕ} {η : ℝ}
    (h : Approx k H D r η) {t : ℕ} (e : Bits t → Ks) (hi : Function.Injective e)
    (z : Obs) (u v : (Ks) → G) :
    (𝔼 x, |averaged k d H D (e x) z (u (e x)) - averaged k d H D (e x) z (v (e x))|) ≤
      η + η + cost d r t := by
  simp_rw [draw]
  refine (Finset.expect_le_expect fun x _ ↦ NativeAux.abs_average _ _ _).trans ?_
  rw [← HelperEntropy.exchange]
  conv_rhs => rw [← expectation_const (sample d) (η + η + cost d r t)]
  apply Mini.Remix.Roll.Wet.supported
  intro X hX
  obtain ⟨b,f,hb⟩ := BinaryAux.draw_short k d X hX
  simp only [hb]
  exact selected e hi b (fun j ↦ localTest k H D (f j + z))
    (fun _ ↦ h _) (fun _ ↦ RelativeMask.bound k H D _) u v

end

/-! ## Uniform bounds in terms of the number of free bits -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "testLaw" => NativeHints.translated k

local notation "Y" => Affine.Body k

variable {G : Type} [AddCommGroup G] [Fintype G]

noncomputable def gap (H : G →+ Y) (D : offer) {t : ℕ} (e : Bits t → Ks)
    (z : Obs) (u v : (Ks) → G) :=
  𝔼 x, |score (testLaw (e x) (z + (0,H (u (e x))))) D -
    score (testLaw (e x) (z + (0,H (v (e x))))) D|

theorem cost {t c r : ℕ} (hn : 2*k ≤ t) (hc : c*(4*r) ≤ 2^(t-2*k)) :
    Real.sqrt ((c:ℝ) * (4 * (r:ℝ) / 2^t)) ≤ Half := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,← ResponseSpread.arithmetic hn,mul_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem finite (d : ℕ) (H : G →+ Y) (D : offer) {r t : ℕ} {η ε : ℝ}
    (hc : Close k d D ε) (h : Approx k H D r η) (ht : 2*k ≤ t)
    (hr : (N+1)^d * (4*(r+1)) ≤ 2^(t-2*k))
    (e : Bits t → Ks) (hi : Function.Injective e) (z : Obs) (u v : (Ks) → G) :
    gap k H D e z u v ≤ ε + ε + Half + (η + η) := by
  have he := estimate k d H D h e hi z u v
  rw [BinaryAux.image_card] at he
  refine le_trans (b := 𝔼 x, (ε + ε +
    |averaged k d H D (e x) z (u (e x)) - averaged k d H D (e x) z (v (e x))|)) ?_ ?_
  · refine Finset.expect_le_expect fun x _ ↦ ?_
    have hh := fun a ↦ replacement k d H D hc (e x) z a
    exact (show ∀ a b c f : ℝ, |a-c| ≤ ε → |b-f| ≤ ε → |a-b| ≤ ε+ε+|c-f| by
      intro a b c f ha hb
      linarith [abs_sub_le a c b,abs_sub_le c f b,abs_sub_comm b f]) _ _ _ _ (hh _) (hh _)
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  linarith [cost k ht hr]

end

theorem uniform (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (G : Type) [AddCommGroup G] [Fintype G]
        (H : G →+ Affine.Body i) (D : ViewObserver i) (r t : ℕ) (η : ℝ),
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        Approx i H D r η → 2*i ≤ t →
        (dimension i+1)^dims (atRoot i) * (4*(r+1)) ≤ 2^(t-2*i) →
        ∀ (e : Bits t → Bits (dimension i)), Function.Injective e →
        ∀ (z : HelperEntropy.Observation i) (u v : Bits (dimension i) → G),
          gap i H D e z u v ≤ ε i + (η + η) := by
  obtain ⟨δ,hδ,ht⟩ := BinaryAux.transfer dims hd hl P
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add hδ hδ)
    DiscreteGaussianTail.half_pow_negligible,?_⟩
  filter_upwards [ht] with i hi
  intro G hG hF H D r t η hD h hn hr e he z u v
  exact finite i (dims (atRoot i)) H D (hi D hD) h hn hr e he z u v

end FormalProof4FHE.LWE.GSWOneCircular.SourceRank
