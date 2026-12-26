import FormalProof4FHE.LWE.GSWOneCircularNativeMeasureFilter

/-! # Giving a polynomial-range partition label to a stored observer -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeMeasure
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)

open NativeBias (uniform_average)
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open NativePublic (bump)
open NativePublic (run)
open NativeParity (offset offset_run)

/-! ## Giving a partition label with the stored key -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "zeroView" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "mark" => stamp (native k) (publicSamples k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval queryCost)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "R" => wideRadius k
local notation "t" => retries k

local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
open NativeShift (shifted shifted_gates shift_ideal)

noncomputable def law (Z : Label) (s : Ks) (D : offer) :=
  run (fresh k) s (Z s) (rawTest D)

noncomputable def centered (Z : Label) (D : offer) :=
  (𝔼 s, law k Z s D) - score uniformView D

theorem real_law (D : offer) : (𝔼 s, law k mark s D) = score realView D :=
  (NativePublic.real_eq k D).symm

theorem zero_law (D : offer) : (𝔼 s, law k 0 s D) = score zeroView D := by
  rw [Tangent.Clique.Direct.Complement.zero_score]
  simp only [law,run,Pi.zero_apply,add_zero]

theorem shifted_law (Z : Label) (s : Ks) (D : offer) (X : Obs) :
    law k Z s (shifted k D X) = run (fresh k) s (X + Z s) (rawTest D) := by
  simp only [law,run,liftObserver,NativeShift.shifted,unpack,readView_storeTranscript,add_assoc,add_comm X]

theorem shifted_centered (Z : Label) (D : offer) (X : Obs) :
    centered k Z (shifted k D X) = 𝔼 s, bias R t s (X + Z s) (rawTest D) := by
  rw [centered,shift_ideal,NativePublic.ideal_eq]
  simp only [shifted_law,bias,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  rfl

variable {I : Type} [Fintype I]

/-- Compare the genuine label with a label drawn from an independent secret.
The stored key follows the same law in both branches. -/
noncomputable def link (Z : Label) (L : Ks → I) (D : I → offer) :=
  |(𝔼 s, law k Z s (D (L s))) - 𝔼 r, 𝔼 s, law k Z s (D (L r))|

noncomputable def joint (Z : Label) (L : Ks → I) (D : I → offer) :=
  |𝔼 s, (law k Z s (D (L s)) - score uniformView (D (L s)))|

theorem joint_bound (Z : Label) (L : Ks → I) (D : I → offer) (B : ℕ)
    (hL : ∀ i, Cell B (fun s ↦ L s = i)) {ε : ℝ}
    (hd : ∀ i X, |centered k Z (shifted k (D i) X)| ≤ ε) :
    joint k Z L D ≤ (Fintype.card I:ℝ)*(Reduction.loss M R t B + ε) := by
  simp only [shifted_centered] at hd
  simp only [joint,NativePublic.ideal_eq]
  exact label_bound R t B L hL Z (fun i ↦ rawTest (D i)) hd

omit [Fintype I] in
theorem link_le (Z : Label) (L : Ks → I) (D : I → offer) {ε : ℝ}
    (hd : ∀ i, |centered k Z (D i)| ≤ ε) : link k Z L D ≤ joint k Z L D + ε := by
  rw [joint,Finset.expect_sub_distrib,link]
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [abs_sub_comm]
  exact uniform_average _ _ (fun r ↦ hd (L r))

theorem largest (Z : Label) (D : I → offer) (L : Ks → I) :
    ∃ i X, ∀ a Y, |centered k Z (shifted k (D a) Y)| ≤ |centered k Z (shifted k (D i) X)| := by
  let _ : Nonempty I := ⟨L (fun _ ↦ false)⟩
  obtain ⟨⟨i,X⟩,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun p : I × Obs ↦ |centered k Z (shifted k (D p.1) p.2)|) Finset.univ_nonempty
  exact ⟨i,X,fun a Y ↦ hi (a,Y) (Finset.mem_univ _)⟩

theorem link_bound (Z : Label) (L : Ks → I) (D : I → offer) (B : ℕ)
    (hL : ∀ i, Cell B (fun s ↦ L s = i)) {ε : ℝ}
    (hd : ∀ i X, |centered k Z (shifted k (D i) X)| ≤ ε) :
    link k Z L D ≤ (Fintype.card I:ℝ)*(Reduction.loss M R t B + ε) + ε := by
  have hh (i : I) : centered k Z (shifted k (D i) 0) = centered k Z (D i) := by
    rw [centered,shift_ideal,centered]
    simp only [shifted_law,zero_add]
    rfl
  refine (link_le k Z L D (ε := ε) ?_).trans (add_le_add (joint_bound k Z L D B hL hd) le_rfl)
  intro i
  rw [← hh]
  exact hd i 0

end

/-! ## Polynomially many labels with bounded residuals -/

section

open NativeShift (shifted shifted_gates)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

abbrev Marks := ∀ k, Bits (dimension k) → HelperEntropy.Observation k

def self : Marks := fun k ↦ stamp (native k) (publicSamples k)

def Hides (Z : Marks) := ∀ (P : Polynomial ℕ) (D : ∀ k, ViewObserver k), Small D P →
  negligible (fun k ↦ ENNReal.ofReal |centered k (Z k) (D k)|)

theorem zero_hides (hl : Hard dimension) : Hides 0 := by
  intro P D hd
  simpa only [centered,Pi.zero_apply,zero_law] using NativeFlip.zero_to_ideal hl P D hd

theorem self_hides (hl : Hard dimension) (hc : Circular) : Hides self := by
  intro P D hd
  simpa only [centered,self,real_law] using NativeFlip.real_to_ideal hl hc P D hd

theorem loss_small (P : Polynomial ℕ) :
    negligible (fun k ↦ ENNReal.ofReal (Reduction.loss (count k) (wideRadius k) (retries k)
      (P.eval k))) := by
  apply Mask.Transport.Flood.loss_negligible _ P
  intro k
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _
    (by unfold narrowPrecision scale; positivity))

variable {I : ℕ → Type} [∀ k, Fintype (I k)]

def Partition (L : ∀ k, Bits (dimension k) → I k) :=
  ∃ B C : Polynomial ℕ, ∀ᶠ k in atTop, Fintype.card (I k) ≤ C.eval k ∧
    ∀ i, Cell (B.eval k) (fun s ↦ L k s = i)

def Budget (P : Polynomial ℕ) (D : ∀ k, I k → ViewObserver k) :=
  ∀ k i, Mixture (StoredParity.Circuit.wires k) (D k i) (P.eval k)

theorem labels {Z : Marks} (hz : Hides Z) (L : ∀ k, Bits (dimension k) → I k)
    (hL : Partition L) (P : Polynomial ℕ) (D : ∀ k, I k → ViewObserver k) (hd : Budget P D) :
    negligible (fun k ↦ ENNReal.ofReal (joint k (Z k) (L k) (D k))) ∧
    negligible (fun k ↦ ENNReal.ofReal (link k (Z k) (L k) (D k))) := by
  obtain ⟨B,C,h⟩ := hL
  choose i X hi using fun k ↦ largest k (Z k) (D k) (L k)
  let F := fun k ↦ shifted k (D k (i k)) (X k)
  have hh := hz (queryPoly P) F (fun k ↦ shifted_gates k P _ (hd k _) _)
  have ht := scaled C (negligible_ofReal_add (loss_small B) hh)
  have he (k : ℕ) (hk : Fintype.card (I k) ≤ C.eval k) :
      (Fintype.card (I k):ℝ) *
        (Reduction.loss (count k) (wideRadius k) (retries k) (B.eval k) +
          |centered k (Z k) (F k)|) ≤
      ((C.eval k:ℕ):ℝ) * (Reduction.loss (count k) (wideRadius k) (retries k) (B.eval k) +
          |centered k (Z k) (F k)|) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by unfold Reduction.loss; positivity)
  constructor
  · refine negligible_of_eventuallyLE ?_ ht
    filter_upwards [h] with k hk
    exact ENNReal.ofReal_le_ofReal ((joint_bound k _ _ _ _ hk.2 (hi k)).trans (he k hk.1))
  · refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ht hh)
    filter_upwards [h] with k hk
    exact ENNReal.ofReal_le_ofReal
      ((link_bound k _ _ _ _ hk.2 (hi k)).trans (add_le_add (he k hk.1) le_rfl))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeMeasure
