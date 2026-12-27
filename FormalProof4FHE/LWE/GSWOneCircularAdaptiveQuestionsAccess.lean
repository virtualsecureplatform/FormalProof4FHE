import FormalProof4FHE.LWE.GSWOneCircularAdaptiveCellsQueries
import FormalProof4FHE.LWE.GSWOneCircularAdaptiveCodingAccess

/-! # From adaptive Boolean questions to the stored GSW game -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveQuestions
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot)
open NativeDisclosure (Families Bounded Safe Paid safe_of_paid restored)
open NativeWindow (Shared Clean Wide prepare sample sample_size wide)
open NativeMoment (Readable Trees)
open ProjectionSize (Enough covers)
open AdaptiveCoding (response Ready halfOrder leave)
open Operational (Reusable)

/-! ## Adaptive questions to a table of arbitrary Boolean functions -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
local notation "Poly" => Polynomial ℕ
local notation "size" => ProjectionSize.length d k

local notation "gap" D:arg => negligible (fun i ↦ ENNReal.ofReal
  (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i)))

/-- The code can collapse strings or repeat coordinates. It can also
depend on the normalized low mask digits and on every response. -/
def Access (l v b : ℕ) (F : ViewObserver k) :=
  ∀ X : Obs, Clean k X → ∃ (I : Type) (_ : Fintype I)
    (E : I → Bits (dimension k) → Bits l),
    Fintype.card I ≤ 2^b ∧ ∀ Y, Clean k Y → Shared k allBits Y X →
      ∃ i H, Trees (v+1) H ∧ response k (restored k F) Y = H ∘ E i

theorem ready {l v w b h u r a : ℕ} {F : ViewObserver k}
    (hf : Access k l v b F) (hv : v+w = l)
    (ht : 0 < r) (hr : (16*2^(a+10))^2 ≤ 2^r)
    (hc : 2^b * l.choose w ≤ 2^h)
    (h₁ : size+v+u+(k+1) ≤ N) (h₂ : h + 2^r*(2*size+(k+1)) ≤ a*u) :
    Ready k d r (restored k F) := by
  intro Y hy hs z f _
  obtain ⟨I,hI,E,he,htree⟩ := hf _ (hy 0)
  refine AdaptiveCells.questions ht hr (covers k d _) (ProjectionSize.card k d) hv
    ((Nat.mul_le_mul_right _ he).trans hc) h₁ h₂
    (fun i s ↦ E i (Parity.combine (f s) z)) _ ?_
  intro T
  obtain ⟨i,H,hd,ha⟩ := htree _ (hy T) (hs T)
  exact AdaptiveCells.pull E
    (show AdaptiveCells.Reads E w (response k (restored k F) (Y T)) from
      ⟨i,H,hd.readable (by omega),ha⟩) (fun s ↦ Parity.combine (f s) z)

theorem security (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Poly) (F : ∀ i, ViewObserver i) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ l v w b h u r a, Access i l v b (F i) ∧ v+w = l ∧ 0 < r ∧
      Enough i r ∧ (16*2^(a+10))^2 ≤ 2^r ∧ 2^b * l.choose w ≤ 2^h ∧
      ProjectionSize.length d i+v+u+(i+1) ≤ dimension i ∧
      h + 2^r*(2*ProjectionSize.length d i+(i+1)) ≤ a*u) :
    Reusable fresh ∧ gap F := by
  refine ⟨Operational.native_correct,AdaptiveCoding.original d hd hl P F hf ?_⟩
  filter_upwards [h] with i hi
  obtain ⟨l,v,w,b,c,u,r,a,he,hv,ht,hn,hr,hc,h₁,h₂⟩ := hi
  exact ⟨_,hn,ready i d he hv ht hr hc h₁ h₂⟩

end

/-! ## Absorbing the cost of small report classes -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "Poly" => Polynomial ℕ
local notation "size" => ProjectionSize.length d k

local notation "R" => NativeMoment.reserve k
local notation "A" => AdaptiveCoding.price k
local notation "m" => 2^(2*halfOrder k)
local notation "gap" D:arg => negligible (fun i ↦ ENNReal.ofReal
  (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i)))

theorem overhead (hk : 1 ≤ k) (hd : d (atRoot k) ≤ dimension (atRoot k)) :
    A * (size+k+1) + m * (2*size+(k+1)) ≤ 514 * R := by
  let p := 2^(2*NativeMoment.order k)
  let B := 2*NativeAux.bits k+k
  have hg : size ≤ NativeAux.bits k := Nat.mul_le_mul_left _ hd
  have hp : A ≤ p := le_trans (show A ≤ 2*NativeMoment.order k by unfold AdaptiveCoding.price; omega)
    (Nat.lt_two_pow_self.le)
  have he : m = 256 * p := by unfold p halfOrder; rw [mul_add,pow_add]; ring
  have hu : size+k+1 ≤ 2*B := by unfold B; omega
  have hv : 2*size+(k+1) ≤ 2*B := by unfold B; omega
  have hm : p * B ≤ R := (NativeMoment.valid k).2.2.2
  rw [he]
  refine (Nat.add_le_add (Nat.mul_le_mul hp hu) (Nat.mul_le_mul_left _ hv)).trans ?_
  calc
    _ = 514 * (p * B) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hm

theorem allocate {a h g w m₀ R₀ : ℕ} (ha : 0 < a)
    (ho : a*(g+k+1) + m₀*(2*g+(k+1)) ≤ 514*R₀)
    (hs : h + 514*R₀ ≤ a*w) :
    ∃ u, g + u + (k+1) ≤ w ∧ h + m₀*(2*g+(k+1)) ≤ a*u := by
  have hv : g+k+1 ≤ w := by
    apply Nat.le_of_mul_le_mul_left _ ha
    omega
  refine ⟨w - (g+k+1),by omega,?_⟩
  rw [Nat.mul_sub]
  omega

theorem available (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Poly) (F : ∀ i, ViewObserver i) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ l v b h, Access i l v b (F i) ∧ v ≤ l ∧ v ≤ dimension i ∧
      2^b * l.choose (l-v) ≤ 2^h ∧
      h + 514 * NativeMoment.reserve i ≤ AdaptiveCoding.price i*(dimension i-v)) :
    Reusable fresh ∧ gap F := by
  apply security d hd hl P F hf
  filter_upwards [h,AdaptiveCoding.vanishing 1,eventually_ge_atTop 1] with i hi hn hk
  obtain ⟨l,v,b,c,he,hv,hu,hc,hb⟩ := hi
  rw [one_mul] at hn
  have ha : 0 < AdaptiveCoding.price i := Nat.sub_pos_of_lt (AdaptiveCoding.large i hn)
  obtain ⟨u,hs,ht⟩ := allocate i ha (overhead i d hk (hd _)) hb
  exact ⟨l,v,l-v,b,c,u,2*halfOrder i,AdaptiveCoding.price i,he,Nat.add_sub_of_le hv,
    by unfold halfOrder; omega,AdaptiveCoding.enough i d (hd _) hn hk,
    AdaptiveCoding.level_size i hn,hc,by omega,ht⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveQuestions
