import FormalProof4FHE.LWE.GSWOneCircularAdaptiveCodingTransfer

/-! # Reading a nonlinear encoding after observing the normalized key -/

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

/-! ## Counting adaptive choices and the number of unread positions -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "size" => ProjectionSize.length d k

def leave (i : ℕ) := 1024 * NativeMoment.reserve i
def budget (i : ℕ) := 768 * NativeMoment.reserve i
def price (i : ℕ) := NativeMoment.order i - 10
def halfOrder (i : ℕ) := NativeMoment.order i + 4

local notation "A" => price k
local notation "t" => halfOrder k
local notation "r" => NativeMoment.reserve k
local notation "j" => NativeMoment.order k
local notation "m" => 2^(2*halfOrder k)

theorem vanishing (c : ℕ) : ∀ᶠ i in atTop, c * leave i ≤ dimension i := by
  simpa only [leave,mul_assoc] using NativeMoment.vanishing (c*1024)

theorem cost (hs : d (atRoot k) ≤ dimension (atRoot k)) :
    budget k + m*(2*size+k) ≤ leave k := by
  have hi : size ≤ NativeAux.bits k := Nat.mul_le_mul_left _ hs
  have hu := (NativeMoment.valid k).2.2.2
  have hm : m = 256 * 2^(2*j) := by unfold halfOrder; rw [mul_add,pow_add]; ring
  rw [hm,mul_assoc,budget,leave]
  have hv := (Nat.mul_le_mul_left (2^(2*j)) (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 hi) k)).trans hu
  omega

theorem large (h : leave k ≤ N) : 10 < j := by
  by_contra! ho
  have hn : 0 < N := by rw [dim_formula]; positivity
  have hv := (NativeMoment.valid k).2.2.1
  have hu : 6*N ≤ 2^10*r := hv.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ho))
  unfold leave at h
  change 6*N ≤ 1024*r at hu
  omega

theorem room (h : leave k ≤ N) : 6*N ≤ 2^A * leave k := by
  have hj := large k h
  rw [leave,← mul_assoc (2^A) 1024,show 1024 = 2^10 by decide,← pow_add,
    price,Nat.sub_add_cancel hj.le]
  exact (NativeMoment.valid k).2.2.1

theorem level_size (h : leave k ≤ N) : (16*2^(A+10))^2 ≤ m := by
  rw [price,Nat.sub_add_cancel (large k h).le,show 16 = 2^4 by decide,
    ← pow_add,← pow_mul,halfOrder,add_comm 4 j,mul_comm]

theorem enough (hs : d (atRoot k) ≤ dimension (atRoot k)) (h : leave k ≤ N) (hk : 1 ≤ k) :
    Enough k (2*t) := by
  have hm : m ≤ N :=
    (Nat.le_mul_of_pos_right _ (show 0 < 2*size+k by omega)).trans
      ((Nat.le_add_left _ _).trans ((cost k d hs).trans h))
  exact (Nat.add_le_add_right hm 1).trans ((NativeBias.available k).trans
    (Nat.le_mul_of_pos_right _ (by unfold narrowPrecision scale; positivity)))

end

/-! ## Adaptive access to nonlinearly encoded orientations of a fresh GSW key -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
local notation "Poly" => Polynomial ℕ

open Operational (Reusable)
local notation "gap" D:arg => negligible (fun i ↦ ENNReal.ofReal
  (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i)))

theorem menu_security (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Poly) (F : ∀ i, ViewObserver i) (hf : Small F P)
    (h : ∀ᶠ i in atTop, Menu i (leave i) (budget i) (restored i (F i))) :
    Reusable fresh ∧ gap F := by
  refine ⟨Operational.native_correct,original d hd hl P F hf ?_⟩
  filter_upwards [h,vanishing 1,eventually_ge_atTop 1] with i hi hn hk
  rw [one_mul] at hn
  have ha : 0 < price i := Nat.sub_pos_of_lt (large i hn)
  exact ⟨_,enough i d (hd _) hn hk,ready i d hi ha (room i hn) (cost i d (hd _))
    (by unfold halfOrder; omega) (level_size i hn)⟩

/-- A reversible encoding may be chosen by the reader at every normalized
key. At a fixed value of the response and low mask digits, at most
2^budget encodings are used. Queries after that choice can be adaptive. -/
def Access (D : ViewObserver k) :=
  ∀ X : Obs, Clean k X → ∃ (I : Type) (_ : Fintype I) (encode : I → Equiv.Perm (Ks)),
    Fintype.card I ≤ 2^(budget k) ∧ ∀ Y, Clean k Y → Shared k allBits Y X →
      ∃ i, Trees (N - leave k + 1) (response k (restored k D) Y ∘ (encode i).symm)

theorem menu_of_access (hn : leave k ≤ N) {D : ViewObserver k} (h : Access k D) :
    Menu k (leave k) (budget k) (restored k D) := by
  intro X hx
  obtain ⟨I,hI,E,hc,he⟩ := h X hx
  refine ⟨I,hI,E,hc,fun Y hy hs ↦ ?_⟩
  obtain ⟨i,hi⟩ := he _ hy hs
  exact ⟨i,hi.readable (by omega)⟩

theorem adaptive (hl : Hard dimension) (P : Poly) (F : ∀ i, ViewObserver i)
    (hf : Small F P) (h : ∀ᶠ i in atTop, Access i (F i)) : Reusable fresh ∧ gap F := by
  apply menu_security dimension (fun _ ↦ le_rfl) hl P F hf
  filter_upwards [h,vanishing 1] with i hi hn
  rw [one_mul] at hn
  exact menu_of_access i hn hi

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveCoding
