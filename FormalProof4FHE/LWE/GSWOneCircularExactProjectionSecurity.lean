import FormalProof4FHE.LWE.GSWOneCircularExactProjectionSeparation

/-! # Security with five exact separating responses -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExactProjection
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)

open VectorOnly (useRange)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWQuadraticPreimageGSW
open PhaseContinuity (Near stable)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open ScaledProduct (Feasible Short)

open ExactColumns (clean evaluate)
open PrecisionGates (twoWidths)
open AnchoredHint (shortRange)
open LeftoverHash (binarySubsetSum)
open Mini.Remix (index_negligible)

/-! ## Conditioning on separation for all choices of five positions -/

section

variable {T : Type} [Fintype T] [Nonempty T] (b : T → Prop) [DecidablePred b]
local notation "good" => Finset.univ.filter (fun x ↦ ¬b x)

theorem majority (hb : (𝔼 x, if b x then (1:ℝ) else 0) < 1/2) :
    (Fintype.card T : ℝ) < 2*((good).card:ℝ) := by
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_boole,div_lt_iff₀ (by positivity)] at hb
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) b
  rw [Finset.card_univ] at h
  have ht := congrArg Nat.cast (α := ℕ) (β := ℝ) h
  rw [Nat.cast_add] at ht
  linarith

theorem restrict (hb : (𝔼 x, if b x then (1:ℝ) else 0) < 1/2) (f : T → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (𝔼 x ∈ good, f x) ≤ 2 * (𝔼 x, f x) := by
  have hh := majority b hb
  have ht : 0 < (Fintype.card T : ℝ) := by positivity
  have hg : 0 < ((good).card:ℝ) := by linarith
  rw [Finset.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,← mul_div_assoc,
    div_le_div_iff₀ hg ht]
  have hu : (∑ x ∈ good, f x) ≤ ∑ x, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ ↦ hf x)
  calc
    _ ≤ (∑ x, f x) * (2*((good).card:ℝ)) :=
      mul_le_mul hu hh.le ht.le (Finset.sum_nonneg fun x _ ↦ hf x)
    _ = _ := by ring

end

section

local notation "coin" i:arg => Associated.Coins (useRange shortRange) i
local notation "slots" i:arg => Fin (Nat.choose (DimFamily.len (useRange shortRange) i) 2)
local notation "hit" h:arg => (if h then (1:ℝ) else 0)
local notation "showing" i:arg a:arg r:arg => output (useRange shortRange) i a r

abbrev Bad (i : ℕ) (r : coin i) : Prop :=
  ∃ a : Fin 5 ↪ slots i, ¬Function.Injective (showing i a r)

noncomputable def goodTapes (i : ℕ) : Finset (coin i) :=
  Finset.univ.filter fun r ↦ ¬Bad i r

theorem separates {i : ℕ} {r : coin i} (hr : r ∈ goodTapes i) (a : Fin 5 ↪ slots i) :
    Function.Injective (showing i a r) := by
  by_contra hn
  exact (Finset.mem_filter.mp hr).2 ⟨a,hn⟩

theorem most :
    ∀ᶠ i in atTop, (𝔼 r, hit (Bad i r)) < 1/2 := by
  have hh := all_five 0
  simp only [pow_zero,one_mul] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr
    (by norm_num : (0:ℝ) < 1/2)))] with i hi
  have ht := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1/2)).mp hi
  exact ht

theorem inhabited : ∀ᶠ i in atTop, (goodTapes i).Nonempty := by
  filter_upwards [most] with i hi
  have hh := majority (Bad i) hi
  have ht : 0 < (Fintype.card (coin i):ℝ) := by positivity
  have hg : 0 < ((goodTapes i).card:ℝ) := by unfold goodTapes; linarith
  exact Finset.card_pos.mp (by exact_mod_cast hg)

end

/-! ## Conditional security given five exact separating responses -/

section

local notation "m" => useRange shortRange
local notation "keys" i:arg => Bits (DimFamily.len (useRange shortRange) i)
local notation "tr" i:arg => NativeTriangle.Table (useRange shortRange) i

local notation "coin" i:arg => Associated.Coins (useRange shortRange) i

local notation "forms" i:arg => Fin (Nat.choose (DimFamily.len (useRange shortRange) i) 2) →
  (Fin (Nat.choose (DimFamily.len (useRange shortRange) i) 2) ×
    Fin (Nat.choose (DimFamily.len (useRange shortRange) i) 2)) → ZMod (modulus (atRoot i))
local notation "gap" i:arg D:arg s:arg v:arg => PhaseLink.discrepancy (useRange shortRange) i D s v
local notation "slots" i:arg => Fin (Nat.choose (DimFamily.len (useRange shortRange) i) 2)

theorem menu (hl : Hard twoWidths) (P T L J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (I : Type) [Fintype I] [Nonempty I], Fintype.card I ≤ J.eval i →
        ∀ (z : (keys i) → (coin i) → I) (a : (keys i) → (coin i) → (Fin 5 ↪ slots i))
          (D : I → ViewObserver i) (U : I → (tr i) → (tr i)) (R : I → (tr i) → (forms i)),
          (∀ l, Mixture (StoredParity.Circuit.wires i) (D l) (P.eval i)) →
          (∀ l, Feasible m i (T.eval i) (L.eval i) (U l) (R l)) →
          (𝔼 s, 𝔼 r ∈ goodTapes i, gap i (D (z s r)) s
            (evaluate m i (U (z s r)) (R (z s r)) (select (a s r)) s r)) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := ExactColumns.menu shortRange hl 5 P T L J
  refine ⟨fun i ↦ ε i + ε i,negligible_ofReal_add he he,?_⟩
  filter_upwards [h,most] with i hi hh
  intro I hI hn hj z a D U R hd hf
  have hx := hi I hj z (fun s r ↦ select (a s r)) D U R hd hf
  rw [← two_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by norm_num))
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  exact restrict (Bad i) hh (fun r ↦ gap i (D (z s r)) s
    (evaluate m i (U (z s r)) (R (z s r)) (select (a s r)) s r)) (fun _ ↦ abs_nonneg _)

end

end FormalProof4FHE.LWE.GSWOneCircular.ExactProjection
