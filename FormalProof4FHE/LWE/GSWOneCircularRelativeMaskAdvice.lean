import FormalProof4FHE.LWE.GSWOneCircularRelativeMaskMotion

/-! # A short hint may choose the center of the comparison -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RelativeMask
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
open NativeAux (compressedView)

/-! ## Choosing the center via a short label and the compressed first draw -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "idx" => atRoot k
local notation "testLaw" => NativeHints.translated k

local notation "Y" => Affine.Body k

local notation "im" => HelperEntropy.Image k

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Move" => Fin (dimension k) → G

local notation "assign" => Bits (dimension k) → HelperEntropy.Observation k
local notation "sample" => NativeAux.draw k

def Approx (H : G →+ Y) (D : offer) (r : ℕ) (η : ℝ) :=
  ∀ X, NativeProtocol.Approx (localTest k H D X) r η

omit [Fintype G] in
theorem bound (H : G →+ Y) (D : offer) (X : Obs) (A : Move) (w : G) :
    |localTest k H D X A w| ≤ 1 := by
  unfold localTest test
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one

theorem exact_rank (H : G →+ Y) (D : offer) {r : ℕ}
    (h : ∀ X, (Matrix.of (localTest k H D X)).rank ≤ r) : Approx k H D r 0 :=
  fun X ↦ NativeProtocol.rank_approx (h X) (bound k H D X)

variable {J : Type} [Fintype J]
local notation "Card" => (Fintype.card (J × HelperEntropy.Image k) : ℝ)
local notation "cost" r:arg => Real.sqrt (Card * (4 * (r:ℝ) / 2^N))

theorem selected (hk : idx ≤ k) (H : G →+ Y) (D : offer) {r : ℕ} {η : ℝ}
    (h : Approx k H D r η) (a : Ks → J) (z : J → Obs) (u v : (Ks) → G)
    (h0 : u (fun _ ↦ false) = v (fun _ ↦ false)) :
    (𝔼 s, |averaged k hk H D s (z (a s)) (u s) -
      averaged k hk H D s (z (a s)) (v s)|) ≤ η + η + cost r := by
  simp_rw [draw]
  refine (Finset.expect_le_expect fun s _ ↦ NativeAux.abs_average _ _ _).trans ?_
  rw [← HelperEntropy.exchange]
  conv_rhs => rw [← expectation_const (sample hk) (η + η + cost r)]
  apply Mini.Remix.Roll.Wet.supported
  intro X hX
  obtain ⟨b,f,hb⟩ := NativeAux.draw_short k hk X hX
  let V := fun j : J × im ↦ localTest k H D (f j.2 + z j.1)
  have he := RowResponse.selected (fun s ↦ (a s,b s)) V (fun j ↦ h _) u v h0
  rw [Fintype.card_fin] at he
  simp only [hb]
  exact he

noncomputable def gap (H : G →+ Y) (D : offer) (y : assign) (u v : (Ks) → G) :=
  𝔼 s, |score (testLaw s (y s + (0,H (u s)))) D -
    score (testLaw s (y s + (0,H (v s)))) D|

theorem finite (hk : idx ≤ k) (H : G →+ Y) (D : offer) {r : ℕ} {η ε : ℝ}
    (hc : Close k hk D ε) (h : Approx k H D r η) (a : Ks → J) (z : J → Obs)
    (u v : (Ks) → G) (h0 : u (fun _ ↦ false) = v (fun _ ↦ false)) :
    gap k H D (z ∘ a) u v ≤ ε + ε + (η + η + cost r) := by
  refine le_trans ?_ (add_le_add (add_le_add (replacement k hk H D hc (z ∘ a) u)
    (replacement k hk H D hc (z ∘ a) v)) (selected k hk H D h a z u v h0))
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  simp only [Function.comp_apply]
  exact (show ∀ x y b c : ℝ, |x-y| ≤ |x-b| + |y-c| + |b-c| by
    intro x y b c
    linarith [abs_sub_le x b y,abs_sub_le b c y,abs_sub_comm y c]) _ _ _ _

end

/-! ## A uniform bound over the group, center and selected translations -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Half" => (1/2:ℝ)^k

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem cost {c r : ℕ} (hn : 2*k ≤ N) (hc : c*(4*r) ≤ 2^(N-2*k)) :
    Real.sqrt ((c:ℝ) * (4 * (r:ℝ) / 2^N)) ≤ Half := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,← ResponseSpread.arithmetic hn,mul_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end

section

theorem uniform (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (G J : Type) [AddCommGroup G] [Fintype G] [Fintype J]
        (H : G →+ Affine.Body i) (D : ViewObserver i) (r : ℕ) (η : ℝ),
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        Approx i H D r η →
        Fintype.card (J × HelperEntropy.Image i) * (4*r) ≤ 2^(dimension i-2*i) →
        ∀ (a : Bits (dimension i) → J) (z : J → HelperEntropy.Observation i)
          (u v : Bits (dimension i) → G),
          u (fun _ ↦ false) = v (fun _ ↦ false) →
          gap i H D (z ∘ a) u v ≤ ε i + (η + η) := by
  obtain ⟨δ,hδ,ht⟩ := NativeAux.transfer hl P
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add hδ hδ)
    DiscreteGaussianTail.half_pow_negligible,?_⟩
  filter_upwards [ht,Mini.Remix.smaller,HintProfile.space] with i hi hk hn
  intro G J hG hF hJ H D r η hd h hr a z u v he
  have hc : Close i hk D (δ i) := fun y ↦ hi hk y (fun _ ↦ D) (fun _ ↦ hd)
  refine (finite i hk H D hc h a z u v he).trans ?_
  linarith [cost i (by omega : 2*i ≤ dimension i) hr]

end

end FormalProof4FHE.LWE.GSWOneCircular.RelativeMask
