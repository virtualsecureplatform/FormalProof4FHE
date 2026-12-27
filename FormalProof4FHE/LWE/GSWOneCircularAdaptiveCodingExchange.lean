import FormalProof4FHE.LWE.GSWOneCircularAdaptiveCodingAccess

/-! # A communication bound with the exact level estimate -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveCoding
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
open ProjectionSize (Accurate Enough covers)

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
local notation "Poly" => Polynomial ℕ
local notation "size" => ProjectionSize.length d k

open Operational (Reusable)
local notation "gap" D:arg => negligible (fun i ↦ ENNReal.ofReal
  (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i)))

def Exchange (a bits : ℕ) (F : Family) :=
  ∀ X : Obs, Clean k X → ∃ f : Obs → Ks → ℝ, NativeSparse.Random a bits f ∧
    ∀ Y s, Clean k Y → Shared k allBits Y X → response k F Y s = f Y s

theorem exchange_ready {a h bits : ℕ} (hh : 0 < h)
    (hr : (16*2^(a+10))^2 ≤ 2^h)
    (hp : bits + 2^h * (2*size+k) ≤ a*N)
    {F : Family} (hf : Exchange k a bits F) : Ready k d h F := by
  intro Y hc hs b u _
  obtain ⟨f,hf,he⟩ := hf (Y 0) (hc 0)
  have hu := hf.pull Y (fun s ↦ Parity.combine (u s) b)
  convert ExactMoment.random_pass hh hr (covers k d h) (ProjectionSize.card k d) hp hu using 1
  funext T s
  exact he _ _ (hc T) (hs T)

/-- The transcript costs one unit per message bit from the key and `a`
units per orientation bit. The charge for the projected image is paid
once for the entire comparison. -/
theorem exchange_security (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Poly) (F : ∀ i, ViewObserver i) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ a h bits, 0 < h ∧ Enough i h ∧ (16*2^(a+10))^2 ≤ 2^h ∧
      bits + 2^h*(2*ProjectionSize.length d i+i) ≤ a*dimension i ∧
      Exchange i a bits (restored i (F i))) :
    Reusable fresh ∧ gap F := by
  refine ⟨Operational.native_correct,original d hd hl P F hf ?_⟩
  filter_upwards [h] with i hi
  obtain ⟨a,r,b,hr,hen,hs,hb,he⟩ := hi
  exact ⟨_,hen,exchange_ready i d hr hs hb he⟩

theorem priced (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Poly) (F : ∀ i, ViewObserver i) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ bits, bits + 256*NativeMoment.reserve i ≤ price i*dimension i ∧
      Exchange i (price i) bits (restored i (F i))) :
    Reusable fresh ∧ gap F := by
  apply exchange_security d hd hl P F hf
  filter_upwards [h,vanishing 1,eventually_ge_atTop 1] with i hi hn hk
  rw [one_mul] at hn
  obtain ⟨b,hb,he⟩ := hi
  refine ⟨_,_,b,?_,enough i d (hd _) hn hk,level_size i hn,?_,he⟩
  · unfold halfOrder
    omega
  have hu := cost i d (hd _)
  unfold budget leave at hu
  omega

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveCoding
