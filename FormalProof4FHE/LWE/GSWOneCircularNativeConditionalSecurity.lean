import FormalProof4FHE.LWE.GSWOneCircularNativeConditionalBound

/-! # Conditional security and arbitrary polynomial-range labels -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.NativeConditional

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard)
open StoredParity.Circuit (Circular)
open NativeMeasure (Marks Hides self law Budget measure parity low)
open NativeOrbit (actual Hidden law_eq as_expectation mean_square)
open NativeShift (shifted shifted_gates)
open NativeDiagonal (probe)
open Extrapolate (score)
open BoundedMoment

/-! ## Taking the absolute value before averaging over secrets -/

section

open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

def Secure (Z : Marks) :=
  ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
    negligible (fun i ↦ ENNReal.ofReal (gap i (Z i) (D i)))

theorem small_moment {Z : Marks} (hz : Hidden Z) (P : Polynomial ℕ)
    (d : ∀ i, Bits (dimension i) → ViewObserver i) (hd : Budget P d) :
    negligible (fun i ↦ ENNReal.ofReal (moment i (Z i) (d i))) := by
  apply SearchFiber.decay_of_square _ (fun i ↦ moment_nonneg i _ _)
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (moment_sq i _ _)) (hz P d hd)

theorem of_hidden {Z : Marks} (hz : Hidden Z) : Secure Z := by
  intro P D hd
  choose X hx using fun i ↦ maximize i (Z i) (D i)
  have ht := small_moment hz (queryPoly P) (fun i ↦ translated i (D i) (X i))
    (fun i x ↦ shifted_gates i P _ (hd i) _)
  refine negligible_of_le ?_ (scaled (size + 1)
    (negligible_ofReal_add (NativeMeasure.loss_small size) (negligible_ofReal_add ht ht)))
  intro i
  simp only [Polynomial.eval_add,Polynomial.eval_one,size_eq]
  exact ENNReal.ofReal_le_ofReal (finite i _ _ (hx i))

theorem of_hides {Z : Marks} (hz : Hides Z) : Secure Z :=
  of_hidden (NativeOrbit.hidden hz)

theorem hides {Z : Marks} (hz : Secure Z) : Hides Z := by
  intro P D hd
  refine negligible_of_le ?_ (hz P D hd)
  intro i
  apply ENNReal.ofReal_le_ofReal
  have ha := Finset.abs_expect_le Finset.univ (fun s ↦ difference i (Z i) s (D i))
  simp only [difference,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at ha
  exact ha

theorem hides_iff (Z : Marks) : Hides Z ↔ Secure Z := ⟨of_hides,hides⟩

theorem zero_secure (hl : Hard dimension) : Secure 0 := of_hides (NativeMeasure.zero_hides hl)

theorem circular_iff (hl : Hard dimension) : Circular ↔ Secure self := by
  rw [NativeOrbit.circular_iff_hidden hl]
  exact ⟨of_hidden,fun h ↦ NativeOrbit.hidden (hides h)⟩

end

/-! ## Secret-dependent selection from any finite observer family -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k

open NativeMeasure (joint link link_le)
variable {I : Type} [Fintype I]

noncomputable def selected (Z : Label) (L : Ks → I) (D : I → offer) :=
  𝔼 s, |difference k Z s (D (L s))|

theorem largest (Z : Label) (L : Ks → I) (D : I → offer) :
    ∃ i, ∀ j, gap k Z (D j) ≤ gap k Z (D i) := by
  let _ : Nonempty I := ⟨L (fun _ ↦ false)⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ gap k Z (D i)) Finset.univ_nonempty
  exact ⟨i,fun j ↦ hi j (Finset.mem_univ _)⟩

theorem selected_le (Z : Label) (L : Ks → I) (D : I → offer) {ε : ℝ}
    (he : ∀ i, gap k Z (D i) ≤ ε) :
    selected k Z L D ≤ (Fintype.card I:ℝ) * ε := by
  have ha (s : Ks) : |difference k Z s (D (L s))| ≤ ∑ i, |difference k Z s (D i)| :=
    Finset.single_le_sum (f := fun i ↦ |difference k Z s (D i)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (L s))
  refine (Finset.expect_le_expect fun s _ ↦ ha s).trans ?_
  rw [Finset.expect_sum_comm]
  exact (Finset.sum_le_sum (fun i _ ↦ he i)).trans (by simp)

omit [Fintype I] in
theorem joint_le (Z : Label) (L : Ks → I) (D : I → offer) :
    joint k Z L D ≤ selected k Z L D :=
  Finset.abs_expect_le _ _

omit [Fintype I] in
theorem link_bound (Z : Label) (L : Ks → I) (D : I → offer) {ε : ℝ}
    (he : ∀ i, gap k Z (D i) ≤ ε) :
    link k Z L D ≤ joint k Z L D + ε := by
  apply link_le
  intro i
  have hh := Finset.abs_expect_le Finset.univ (fun s ↦ difference k Z s (D i))
  simp only [difference,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at hh
  exact hh.trans (he i)

end

/-! ## No restriction on a polynomial-range label -/

section

open NativeMeasure (joint link)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

variable {I : ℕ → Type} [∀ k, Fintype (I k)]

/-- The label can be an arbitrary function of the secret. Its range,
and the circuit size for each fixed label, are polynomially bounded. -/
theorem labels {Z : Marks} (hz : Hides Z) (L : ∀ k, Bits (dimension k) → I k)
    (C : Polynomial ℕ) (hc : ∀ᶠ k in atTop, Fintype.card (I k) ≤ C.eval k)
    (P : Polynomial ℕ) (D : ∀ k, I k → ViewObserver k) (hd : Budget P D) :
    negligible (fun k ↦ ENNReal.ofReal (selected k (Z k) (L k) (D k))) ∧
    negligible (fun k ↦ ENNReal.ofReal (joint k (Z k) (L k) (D k))) ∧
    negligible (fun k ↦ ENNReal.ofReal (link k (Z k) (L k) (D k))) := by
  choose i hi using fun k ↦ largest k (Z k) (L k) (D k)
  have hh := of_hides hz P (fun k ↦ D k (i k)) (fun k ↦ hd k _)
  have hs : negligible (fun k ↦ ENNReal.ofReal (selected k (Z k) (L k) (D k))) := by
    refine negligible_of_eventuallyLE ?_ (scaled C hh)
    filter_upwards [hc] with k hk
    refine ENNReal.ofReal_le_ofReal ((selected_le k _ _ _ (hi k)).trans ?_)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
      (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _)
  have hj : negligible (fun k ↦ ENNReal.ofReal (joint k (Z k) (L k) (D k))) :=
    negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal (joint_le k _ _ _)) hs
  refine ⟨hs,hj,negligible_of_le ?_ (negligible_ofReal_add hj hh)⟩
  exact fun k ↦ ENNReal.ofReal_le_ofReal (link_bound k _ _ _ (hi k))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeConditional
