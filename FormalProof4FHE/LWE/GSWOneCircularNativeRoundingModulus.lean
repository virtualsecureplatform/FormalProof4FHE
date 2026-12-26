import FormalProof4FHE.LWE.GSWOneCircularNativeLibraryCoins
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixRoundGame

/-! # Decision tests on the leading digits of fresh GSW samples -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRounding
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open StoredParity.Circuit.Correction (Batch)
open StoredParity.Circuit.Correction.Affine (Secret)
open StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open IntervalCover.Circuit.Gates.Decode (unpack)
open Extrapolate (score)
open Sketch (accept)

/-! ## Probabilities of deterministic tests and finite averages -/

section

variable {X Y : Type} [Fintype X] [Fintype Y]

noncomputable def yes (b : Bool) : ℝ := @ite ℝ (b = true) (Classical.propDecidable _) 1 0

theorem yes_eq (b : Bool) : yes b = accept (pure b) := by cases b <;> simp [yes, Sketch.accept]

theorem flipped (b : Bool) : yes (!b) = 1 - yes b := by cases b <;> simp [yes]

noncomputable def prob (P : ProbComp X) (f : X → Bool) := expectation P (fun x ↦ yes (f x))

theorem complement (P : ProbComp X) (f : X → Bool) :
    prob P (fun x ↦ !(f x)) = 1 - prob P f := by
  apply eq_sub_of_add_eq
  rw [prob,prob, ← expectation_add]
  simp only [flipped, sub_add_cancel, expectation_const]

theorem avg [SampleableType X] (f : X → ℝ) : expectation ($ᵗ X) f = 𝔼 x, f x := by
  rw [SquaredBias.expectation_uniform_eq_sum_div,Fintype.expect_eq_sum_div_card]

theorem addRight [AddCommGroup X] (f : X → ℝ) (a : X) :
    (𝔼 x, f (x + a)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ ↦ rfl)

theorem addLeft [AddCommGroup X] (f : X → ℝ) (a : X) :
    (𝔼 x, f (a + x)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addLeft a) _ _ (fun _ ↦ rfl)

theorem prod (f : X × Y → ℝ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x,y) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type,Fintype.card_prod,
    Nat.cast_mul,← Finset.sum_div, div_div,mul_comm (Fintype.card Y : ℝ) _]

theorem average_le [Nonempty X] (f : X → ℝ) {c : ℝ} (h : ∀ x, |f x| ≤ c) :
    |𝔼 x, f x| ≤ c := by
  rw [abs_le]
  exact ⟨Finset.le_expect Finset.univ_nonempty fun x _ ↦ (abs_le.mp (h x)).1,
    Finset.expect_le Finset.univ_nonempty fun x _ ↦ (abs_le.mp (h x)).2⟩

theorem fix [Nonempty X] (f : X → ℝ) : ∃ x, |𝔼 y, f y| ≤ |f x| := by
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ (fun y ↦ |f y|) Finset.univ_nonempty
  exact ⟨x, average_le _ fun y ↦ hx y (Finset.mem_univ _)⟩

theorem sum_pick [Nonempty X] (f : X → ℝ) :
    ∃ x, |∑ y, f y| ≤ (Fintype.card X : ℝ) * |f x| := by
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ (fun y ↦ |f y|) Finset.univ_nonempty
  refine ⟨x,(Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
  simpa using (Finset.sum_le_card_nsmul _ _ _ hx)

end

/-! ## Acceptances after discarding low digits -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Secret k
local notation "Ref" => Batch k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "pub" => publicSamples k
local notation "SmallBatch" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k)
local notation "w" => (width k - GSWOneCircular.cutoff k)
local notation "src" => batch (radixSize k) (dimension k) (count k) w
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "wire" => StoredParity.Circuit.wires k
local notation "Fn" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k) → Bool
local notation "Old" => StoredParity.Circuit.View k → Bool
local notation "tap" f:arg => (fun x ↦ (pure (f x) : ProbComp Bool))

theorem score_eq {X : Type} [Fintype X] (P : ProbComp X) (f : X → Bool) :
    score P (tap f) = prob P f := by
  rw [Fixed.expand]
  simp only [prob,expectation,yes_eq]

noncomputable def freshGap (F : Old) :=
  score realView (tap F) - score idealView (tap F)

noncomputable def full (F : Old) (s : Ks) :=
  prob (key s) (F ∘ save) - 𝔼 X : Ref, yes (F (save X))

theorem fresh_eq (F : Old) : freshGap k F = 𝔼 s, full k F s := by
  rw [freshGap,score_eq,score_eq,prob,prob,
    expectation_congr_evalDist (real_normalized _ _ _ _)]
  simp only [full,prob,GSWOneCircular.ideal,Span.bind_E,expectation_pure,
    expectation_map,avg,Function.comp_apply,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty]

noncomputable def compact (f : Fn) (s : Ks) :=
  prob (dyadicKey k s) f - 𝔼 X, yes (f X)

noncomputable def error := penalty k + GSWOneCircular.overhead M k

theorem error_small : negligible (fun i ↦ ENNReal.ofReal (error i)) :=
  negligible_ofReal_add penalty_small GSWOneCircular.native_overhead_negligible

theorem down_shift (X : Ref) (Y : SmallBatch) :
    shrink k (X + liftSmall k Y) = shrink k X + Y := by
  refine Prod.ext ?_ ?_
  · ext i j
    exact down_add_up k _ _
  · funext j
    exact down_add_up k _ _

theorem uniform_down_joint (P : (SmallBatch) → ℝ) :
    (𝔼 X, P (shrink k X)) = 𝔼 Y, P Y := by
  calc
    _ = 𝔼 Y, 𝔼 X, P (shrink k (X + liftSmall k Y)) := by
      simp_rw [addRight (fun X ↦ P (shrink k X))]
      rw [Finset.expect_const Finset.univ_nonempty]
    _ = _ := by
      rw [Finset.expect_comm]
      simp_rw [down_shift,addLeft]
      rw [Finset.expect_const Finset.univ_nonempty]

theorem direct (f : Fn) (s : Ks) :
    |full k (f ∘ readSmall k) s - compact k f s| ≤ error k := by
  have hu := uniform_down_joint k (fun Y ↦ yes (f Y))
  simp only [full,readSmall,unpack,Function.comp_def,readView_storeTranscript,
    compact,hu,sub_sub_sub_cancel_right]
  exact (abs_sub_le _ (prob (smallKey k s) f) _).trans
    (add_le_add (small_distance k s (fun X ↦ f X = true))
      (dyadic_distance k s (fun X ↦ f X = true)))

theorem read_gates (f : Fn) {r : ℕ} (hf : Builds (src) {f} r) :
    Builds wire {f ∘ readSmall k} r := by
  have h := hf.subst (readSmall k)
  unfold pull at h
  rw [Set.image_singleton] at h
  exact ((read_small_wires k).series h).budget (by omega)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeRounding
