import FormalProof4FHE.LWE.GSWOneCircularWalshProfileFamily

/-! # Convex combinations of autocorrelations on the normalized key -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshProfile

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct

open WalshBand (band part cut_bound oneNorm oneNorm_mean middle contrast retained)

/-! ## Autocorrelation and convex mixtures of response profiles -/

section

variable {n h u : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ

/-- Mean probability that two runs with independent coins both
accept, with the orientations separated by the fixed XOR vector t. -/
noncomputable def pairs (f : Fn) (t : K) := 𝔼 s, f s * f (combine s t)

theorem square (f : Fn) (w : K) : coefficient (pairs f) w = coefficient f w ^ 2 := by
  rw [coefficient]
  simp only [pairs,Finset.mul_expect]
  rw [Finset.expect_comm,pow_two]
  conv_rhs => lhs; rw [coefficient]
  rw [Finset.expect_mul]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  have h := NativeBias.shift_coefficient f s w
  rw [coefficient] at h
  calc
    _ = f s * (𝔼 t, (walsh w t : ℝ) * f (combine s t)) := by
      rw [Finset.mul_expect]
      exact Finset.expect_congr rfl fun t _ ↦ by ring
    _ = _ := by rw [h]; ring

variable {J : Type} [Fintype J]

def Blends (L : J → Fn) (f : Fn) :=
  ∃ p : J → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
    ∀ t, pairs f t = ∑ j, p j * pairs (L j) t

theorem blended_square {L : J → Fn} {f : Fn} {p : J → ℝ}
    (h : ∀ t, pairs f t = ∑ j, p j * pairs (L j) t) (w : K) :
    coefficient f w ^ 2 = ∑ j, p j * coefficient (L j) w ^ 2 := by
  simp only [← square]
  simp only [coefficient,h,Finset.mul_sum,Finset.expect_sum_comm,Finset.mul_expect]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.expect_congr rfl fun t _ ↦ by ring

theorem majorized {L : J → Fn} {f : Fn} (h : Blends L f) : Majorized L f := by
  obtain ⟨p,hp,hs,he⟩ := h
  have hne : (Finset.univ : Finset J).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hs
    exact zero_ne_one hs
  intro w _
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i ↦ coefficient (L i) w ^ 2) hne
  refine ⟨j,le_of_sq_le_sq ?_ (abs_nonneg _)⟩
  rw [sq_abs,sq_abs,blended_square he]
  calc
    _ ≤ ∑ i, p i * coefficient (L j) w ^ 2 :=
      Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hj i hi) (hp i)
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

end

/-! ## An autocorrelation test directly on the normalized view -/

section

open OracleComp BoundedMoment Filter
open scoped FormalProof4FHE ENNReal
open WalshBand (scale_cancel)
open WalshMatch (partialMean portionSum value)
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open GSWStoredSecurityView GSWMixedStoredView
open NativeBias (pay payoff)
open NativeOrientation (select pivot normal select_normal act)
open NativeWindow (Shared Wide wide)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (blank)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "extra" => 64 * (NativeAux.bits k + k + 1) ≤ N/5
local notation "clean" Y:arg => select k Y = emptyBits

/-- Fix the bodies and all lower mask digits. The paired acceptance
rates may vary throughout the convex hull of a common list of profiles. -/
def PairMenu (d : offer) :=
  ∀ X, (clean X) → ∃ (J : Type) (_ : Fintype J) (L : J → K → ℝ),
    Fintype.card J ≤ 2^(N/6) ∧ (∀ i s, |L i s| ≤ 1) ∧
    ∀ Y, (clean Y) → Shared k Finset.univ Y X → Blends L (row k d Y)

theorem pair_menu (hx : extra) (d : offer) (h : PairMenu k d) : Menu k d := by
  refine ⟨fun _ ↦ Finset.univ,fun X hc ↦ ⟨fun _ _ _ ↦ rfl,?_⟩⟩
  obtain ⟨J,hJ,L,hl,hs,he⟩ := h X hc
  refine ⟨N/6,J,hJ,L,hl,?_,hs,fun Y hy hu ↦ majorized (he Y hy hu)⟩
  rw [Finset.card_univ,Fintype.card_fin]
  omega

theorem autocorrelation (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (h : ∀ᶠ i in atTop, PairMenu i (d i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  refine original hl P d hd ?_
  filter_upwards [h,WalshBand.eventually_extra] with i hi hx
  exact pair_menu i hx _ hi

end

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshProfile
