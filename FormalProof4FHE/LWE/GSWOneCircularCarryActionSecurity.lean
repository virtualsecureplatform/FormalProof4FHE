import FormalProof4FHE.LWE.GSWOneCircularCarryActionGates

/-! # Security with adaptive linear combinations of the hidden carries -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CarryAction
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open RoundTriangle (Report maskWidth tail)
open Sketch (accept)
open VectorOnly (useRange)
open RoundCarry (first carry view)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Correction (multiply mulCost)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

section

variable (u : AnchoredHint.Range)
local notation "f" => useRange u
local notation "keys" i:arg => Bits (DimFamily.len (useRange u) i)
local notation "test" i:arg => RoundCarry.Input (useRange u) i → ProbComp Bool
local notation "wire" i:arg => RoundCarry.signals (useRange u) i
local notation "judge" i:arg D:arg => RoundCarry.observer (useRange u) i D
local notation "base" i:arg F:arg => score ($ᵗ RoundCarry.Input (useRange u) i) F
local notation "adv" i:arg D:arg => advantage (native i) (dimension i) (publicSamples i) (fresh i) D
local notation "err" i:arg s:arg F:arg => |RoundCarry.at_key (useRange u) i s false F -
  score ($ᵗ RoundCarry.Input (useRange u) i) F|

local notation "mix" i:arg => MatrixRule (useRange u) i
local notation "offset" i:arg => OffsetRule (useRange u) i
local notation "fee" i:arg s:arg R:arg U:arg F:arg => error (useRange u) i s R U F
local notation "actual" i:arg s:arg F:arg => RoundCarry.at_key (useRange u) i s true F
local notation "out" i:arg s:arg R:arg U:arg F:arg => response (useRange u) i s R U F

theorem estimate (hl : Hard u.dim) (P Q J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L], Fintype.card L ≤ J.eval i →
        ∀ (z : (keys i) → L) (R : L → (mix i)) (U : L → (offset i)) (F : L → (test i)),
          (∀ l, Ready f i (Q.eval i) (R l) (U l)) →
          (∀ l, Mixture (wire i) (F l) (P.eval i)) →
          (𝔼 s, fee i s (R (z s)) (U (z s)) (F (z s))) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := RoundCarry.estimate u hl (budget P Q) J
  refine ⟨ε,he,?_⟩
  filter_upwards [h,smaller] with i hi hk
  intro L hL hj z R U F hr hf
  have ht := hi L hj z (fun l ↦ F l ∘ convert (R l) (U l))
    (fun l ↦ efficient f i hk P Q (hr l) (hf l))
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) ht
  intro s _
  exact (secure_law f i s _ (hr (z s)).1 _).symm

theorem secure (hl : Hard u.dim) (P Q : Polynomial ℕ) (R : ∀ i, mix i) (U : ∀ i, offset i)
    (F : ∀ i, test i) (hr : ∀ᶠ i in atTop, Ready f i (Q.eval i) (R i) (U i))
    (hf : ∀ᶠ i in atTop, Mixture (wire i) (F i) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (𝔼 s, fee i s (R i) (U i) (F i))) := by
  obtain ⟨ε,he,h⟩ := estimate u hl P Q 1
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [h,hr,hf] with i hi hv hw
  exact ENNReal.ofReal_le_ofReal (hi Unit (by simp) (fun _ ↦ ()) (fun _ ↦ R i)
    (fun _ ↦ U i) (fun _ ↦ F i) (fun _ ↦ hv) (fun _ ↦ hw))

noncomputable def distance (i : ℕ) (R : mix i) (U : offset i) (F : test i) :=
  |(𝔼 s, actual i s F) - 𝔼 s, out i s R U F|

theorem compare (i : ℕ) (R : mix i) (U : offset i) (F : test i) :
    |RoundCarry.gap f i F - distance u i R U F| ≤
      (𝔼 s, err i s F) + (𝔼 s, fee i s R U F) := by
  unfold RoundCarry.gap RoundCarry.mean distance
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  have hh (g : (keys i) → ℝ) :
      |(𝔼 s, g s) - base i F| ≤ 𝔼 s, |g s - base i F| := by
    have hx := Finset.abs_expect_le Finset.univ (fun s ↦ g s - base i F)
    rwa [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at hx
  exact (abs_sub_le _ (base i F) _).trans
    (add_le_add (hh _) ((abs_sub_comm _ _).le.trans (hh _)))

theorem close (hl : Hard u.dim) (P Q : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P) (R : ∀ i, mix i) (U : ∀ i, offset i)
    (hr : ∀ᶠ i in atTop, Ready f i (Q.eval i) (R i) (U i)) :
    negligible (fun i ↦ ENNReal.ofReal |adv i (D i) - distance u i (R i) (U i) (judge i (D i))|) := by
  let F := fun i ↦ judge i (D i)
  let B := NativeTriangle.budget P
  have hf := RoundCarry.efficient u P D hd
  obtain ⟨ε,he,h⟩ := RoundCarry.estimate u hl B 1
  have ht := secure u hl B Q R U F hr hf
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (RoundCarry.close u hl P D hd) (negligible_ofReal_add he ht))
  filter_upwards [h,hf] with i hi hv
  apply ENNReal.ofReal_le_ofReal
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  exact (compare u i _ _ _).trans (add_le_add (hi Unit (by simp) (fun _ ↦ ())
    (fun _ ↦ F i) (fun _ ↦ hv)) le_rfl)

theorem sufficient (hl : Hard u.dim)
    (hs : ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      ∃ (Q : Polynomial ℕ) (R : ∀ i, mix i) (U : ∀ i, offset i),
        (∀ᶠ i in atTop, Ready f i (Q.eval i) (R i) (U i)) ∧
        negligible (fun i ↦ ENNReal.ofReal (distance u i (R i) (U i) (judge i (D i))))) :
    Circular := by
  intro P D hd
  obtain ⟨Q,R,U,h,h'⟩ := hs P D hd
  refine negligible_of_le ?_ (negligible_ofReal_add h' (close u hl P Q D hd R U h))
  intro i
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

end

end FormalProof4FHE.LWE.GSWOneCircular.CarryAction
