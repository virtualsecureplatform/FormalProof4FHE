import FormalProof4FHE.LWE.GSWOneCircularHiddenPositionsVolume

/-! # A short random change in the encrypted key -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.HiddenPositions

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)

open NativeDiagonal (probe)
open DigitSlice (layer avg)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)
open LocalReserve (average total triangle convex selection)

open FreshSphere (flip flip_eq sphere)
open CountTails (balance loss hits radix exponent bits)
open InsideKey (restrict assemble)
open ProjectionTest (Near Private Energy label pooled)

/-! ## All distances down to twice the scale with advice -/

section

open PrecisionGates (twoWidths twoWidths_fits)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "fix" => observe k

local notation "m" => atRoot k

variable {J : Type} [Fintype J]

theorem half {g j : ℕ} {ε : ℝ} (h : All k (twoWidths m) g ε)
    (hj : j ≤ N / 2)
    (hs : Enough k (twoWidths m) j ((dimension k).choose j) (2^advice k))
    (hc : Fintype.card J ≤ 2^advice k)
    (a : Ks → Ks → J) (D : Ks × J → offer) (u v : Ks × J → Ks)
    (hD : ∀ t, Mixture wire (D t) g) :
    (𝔼 s, 𝔼 t ∈ sphere s j,
      |fix (D (t,a s t)) s (u (t,a s t)) - fix (D (t,a s t)) s (v (t,a s t))|) ≤ ε := by
  have : Nonempty (Choices N j) := Fintype.card_pos_iff.mp
    (by rw [volume]; exact Nat.choose_pos (by omega))
  rw [swap j (fun s t ↦ |fix (D (t,a s t)) s (u (t,a s t)) - fix (D (t,a s t)) s (v (t,a s t))|)]
  refine h (Choices N j) J j Subtype.val
    (fun p ↦ a (FreshSphere.flip p.1 p.2.val) p.1) D u v (fun x ↦ (size x).le)
    Subtype.val_injective ?_ hD
  rw [volume,Enough]
  exact (Nat.mul_le_mul_right _ hc).trans hs

theorem both {g j : ℕ} {ε : ℝ} (h : All k (twoWidths m) g ε)
    (hr : ∀ r, reachNear k ≤ r → r ≤ N / 2 →
      Enough k (twoWidths m) r ((dimension k).choose r) (2 ^ advice k))
    (hj : reachNear k ≤ j) (ht : j + reachNear k ≤ N)
    (hc : Fintype.card J ≤ 2^advice k)
    (a : Ks → Ks → J) (D : Ks × J → offer) (u v : Ks × J → Ks)
    (hD : ∀ t, Mixture wire (D t) g) :
    (𝔼 s, 𝔼 t ∈ sphere s j,
      |fix (D (t,a s t)) s (u (t,a s t)) - fix (D (t,a s t)) s (v (t,a s t))|) ≤ ε := by
  by_cases hm : j ≤ N / 2
  · exact half k h hm (hr _ hj hm) hc a D u v hD
  rw [inverse j (by omega) (fun s t ↦
    |fix (D (t,a s t)) s (u (t,a s t)) - fix (D (t,a s t)) s (v (t,a s t))|)]
  let e := fun p : Ks × J ↦ (invert p.1,p.2)
  exact half k h (j := N-j) (by omega) (hr _ (by omega) (by omega)) hc
    (fun s t ↦ a s (invert t)) (D ∘ e) (u ∘ e) (v ∘ e) (fun p ↦ hD (e p))

end

theorem all (hl : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (J : Type) [Fintype J] (j : ℕ)
        (a : Bits (dimension i) → Bits (dimension i) → J)
        (D : Bits (dimension i) × J → ViewObserver i)
        (u v : Bits (dimension i) × J → Bits (dimension i)),
        reachNear i ≤ j → j + reachNear i ≤ dimension i → Fintype.card J ≤ 2^advice i →
        (∀ t, Mixture (StoredParity.Circuit.wires i) (D t) (P.eval i)) →
        (𝔼 s, 𝔼 t ∈ sphere s j,
          |observe i (D (t,a s t)) s (u (t,a s t)) -
            observe i (D (t,a s t)) s (v (t,a s t))|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := security twoWidths twoWidths_fits hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h,room] with i hi hr
  intro J _ j a D u v hj ht hc hD
  exact both i hi hr.2 hj ht hc a D u v hD

end

/-! ## Moving the message by a uniform set of twice the scale -/

section

open PrecisionGates (twoWidths)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "fix" => observe k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

noncomputable def change (j : ℕ) (D : offer) :=
  |𝔼 s : Ks, (fix D s s - 𝔼 t ∈ sphere s j, fix D s t)|

theorem compare (D : offer) {j : ℕ} (hj : j ≤ N) :
    |adv D - change k j D| ≤ 𝔼 s, 𝔼 t ∈ sphere s j, |fix D s t - fix D s (blank k)| := by
  rw [NativeHints.advantage_eq,change]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect ?_)
  intro s _
  have hs : (sphere s j).Nonempty :=
    Finset.card_pos.mp (by rw [FreshSphere.card]; exact Nat.choose_pos hj)
  rw [sub_sub_sub_cancel_left]
  conv_lhs => arg 1; rhs; rw [← Finset.expect_const hs (fix D s (blank k))]
  rw [← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

end

theorem uniform (hl : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (j : ℕ) (D : ViewObserver i),
        reachNear i ≤ j → j + reachNear i ≤ dimension i →
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        |advantage (native i) (dimension i) (publicSamples i) (fresh i) D - change i j D| ≤ ε i := by
  obtain ⟨ε,he,h⟩ := all hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro j D hj ht hD
  refine (compare i D (by omega : j ≤ dimension i)).trans
    (hi Unit j (fun _ _ ↦ ()) (fun _ ↦ D) Prod.fst (fun _ ↦ blank i)
      hj ht ?_ (fun _ ↦ hD))
  rw [Fintype.card_unit]
  exact Nat.one_le_two_pow

theorem iff_band (hl : Hard twoWidths) (j : ℕ → ℕ)
    (hj : ∀ᶠ i in atTop, reachNear i ≤ j i ∧ j i + reachNear i ≤ dimension i) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (change i (j i) (D i))) := by
  constructor <;> intro h P D hD
  all_goals
    obtain ⟨ε,he,hh⟩ := uniform hl P
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (h P D hD) he)
    filter_upwards [hh,hj] with i hi hr
    apply ENNReal.ofReal_le_ofReal
    have hu := hi (j i) (D i) hr.1 hr.2 (hD i)
    linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2]

theorem circular_iff (hl : Hard twoWidths) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (change i (reachNear i) (D i))) := by
  refine iff_band hl reachNear ?_
  filter_upwards [room] with i hi
  exact ⟨le_rfl,by rw [← two_mul]; exact hi.1⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.HiddenPositions
