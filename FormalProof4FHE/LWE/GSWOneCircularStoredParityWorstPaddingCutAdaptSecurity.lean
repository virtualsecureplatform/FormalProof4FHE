import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAdaptChoose

/-! # Adaptive choice of a product pair for the original fresh GSW game -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public.Rounded.Adaptive

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


local notation "Active" => {j : Edge k // live k l j}
local notation "Perm" => Equiv.Perm (Fin (dimension l))


def roundedMenu (h : Room) (J : Polynomial ℕ) (a : ℕ) :=
  ∃ F : Active → Trial k l, (∀ i, Cheap k (F i) (J.eval k) ∧ readsLabels k (F i)) ∧
    1 ≤ (a:ℝ) * ∑ i, (uniformRate (F i).accept -
      8*(8*(n:ℝ)^2)*exactRisk k h i.val (F i))

def intervalMenu (ρ : Flood) (h : Room) (J : Polynomial ℕ) (a : ℕ) :=
  ∃ F : Active → Trial k l, (∀ i, Cheap k (F i) (J.eval k)) ∧
    1 ≤ (a:ℝ) * ∑ i, (uniformRate (F i).accept -
      4*(8*(n:ℝ)^2)*mistake k ρ h i.val (F i))

noncomputable def allowance (A : Polynomial ℕ) := A*(Polynomial.C (2*25^5)*size)

theorem circular_of_rounded_menu (hl : Hard dimension) (A J : Polynomial ℕ)
    (ht : ∀ᶠ i in atTop, ∀ h : LayoutFit i (atRoot i) (publicSamples i),
      roundedMenu i h J (A.eval i)) : Circular := by
  apply circular_of_labels hl (allowance A) J
  filter_upwards [ht] with t hm
  intro h j hj
  obtain ⟨F,hF,hg⟩ := hm h
  let v : {j : Edge t // live t (atRoot t) j} := ⟨j,hj⟩
  let := Nonempty.intro v
  obtain ⟨i,ha,he⟩ := pick (A.eval t) _ (linear_count t)
    (fun i ↦ uniformRate (F i).accept)
    (fun i ↦ 8*(8*(dimension (atRoot t):ℝ)^2)*exactRisk t h i.val (F i))
    (fun i ↦ mul_nonneg (by positivity) (exact_nonnegative t h _ _)) hg
  refine ⟨_,cheap t h (move t i v) (hF i).1,labels t h _ (hF i).2,?_,?_⟩
  · rw [density,allowance,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C,size_eq]
    exact ha
  rw [density,show j = v.val by rfl,risk_eq]
  exact per_pair (l := atRoot t) (by norm_num) he

theorem circular_of_interval_menu (ρ : Flood) (hl : Hard dimension) (A J : Polynomial ℕ)
    (ht : ∀ᶠ i in atTop, ∀ h : LayoutFit i (atRoot i) (publicSamples i),
      intervalMenu i ρ h J (A.eval i)) : Circular := by
  apply circular_of_interval_density ρ hl (allowance A) J
  filter_upwards [ht] with t hm
  intro h j hj
  obtain ⟨F,hF,hg⟩ := hm h
  let v : {j : Edge t // live t (atRoot t) j} := ⟨j,hj⟩
  let := Nonempty.intro v
  obtain ⟨i,ha,he⟩ := pick (A.eval t) _ (linear_count t)
    (fun i ↦ uniformRate (F i).accept)
    (fun i ↦ 4*(8*(dimension (atRoot t):ℝ)^2)*mistake t ρ h i.val (F i))
    (fun i ↦ mul_nonneg (by positivity) (mistake_nonnegative t ρ h _ _)) hg
  refine ⟨_,cheap t h (move t i v) (hF i),?_,?_⟩
  · rw [density,allowance,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C,size_eq]
    exact ha
  rw [density,show j = v.val by rfl,mistake_eq]
  exact per_pair (l := atRoot t) (by norm_num) he

end Mini.Remix.Roll.Wet.Public.Rounded.Adaptive

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
