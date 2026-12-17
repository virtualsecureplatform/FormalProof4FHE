import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutInterpolateTest

/-! # One LWE comparison for either choice of planted secret -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation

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


local notation "Family" => T → Trial k l
local notation "Offset" => Secret l → Batch l → T
local notation "starts" m:arg q:arg => Fin (m*q) → T
local notation "wReal" => ((w:ℕ):ℝ)


local notation "Active" => {j : Edge k // live k l j}
local notation "Vec" => Fin (dimension l) → T
local notation "Plans" => (Fin (dimension l) → T) → Trial k l
open Rounded
open Rounded.Adaptive (left right)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

variable (ρ : Flood)
local notation "wide" => ProbComp.sampleIID (count l) (ρ.sample l)

noncomputable def price (J : Polynomial ℕ) :=
  let u := (Polynomial.X+1 : Polynomial ℕ)^2
  let v := 2*(Polynomial.X+1 : Polynomial ℕ)
  (size+1)*rowPolynomial*u*attachCost size u + (swapCost+testCost size (v+v) J)

noncomputable def detector (h : Room) (i : Active) (s : Secret l) (e : Err) (F : TrialRow) :=
  let o := left k l i
  (probe k h i s F ∘ orient o (s o)) ∘ attach o (clear o s) e

theorem compile (hk : 1 ≤ k) (h : Room) (i : Active) (s : Secret l) (e : Err)
    {F : TrialRow} {J : Polynomial ℕ} (hf : Fast k F (J.eval k)) :
    Builds raw {detector k h i s e F} ((price J).eval k) := by
  let o := left k l i
  have ht := (bundle (attach_gate o (clear o s) e)).series
    ((routed k hk h i s hf).subst (attach o (clear o s) e))
  simp only [pull,Set.image_singleton] at ht
  apply ht.budget
  have hm := poly_mono rowPolynomial h.below
  rw [rowPolynomial_eval,rowPolynomial_eval] at hm
  have hd := h.cols
  have hu := h.below
  rw [Disclosure.Selective.Counts.high_width k hk]
  simp only [price,attachCost,bodyCost,testCost,phaseCost,Cell.diffCost,Gates.addPrice,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_zero,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval,width,scale]
  gcongr

noncomputable def branch (h : Room) (i : Active) (F : TrialRow) (s : Secret l)
    (e : Err) (t : Secret l) (u : Err) (A : Pad l) :=
  let o := left k l i
  flag (¬ Roll.accurate k h i.val s (F (orient o (s o) (plant o A s t e u))))

theorem compare (hk : 1 ≤ k) (h : Room) (i : Active) (s : Secret l) (e : Err)
    {F : TrialRow} {J : Polynomial ℕ} (hf : Fast k F (J.eval k))
    {δ : ℝ} (hd : close ρ l ((price J).eval k) δ) :
    (𝔼 A, flag (¬ Roll.accurate k h i.val s (F (observation s A e)))) ≤
      (𝔼 t, expectation wide (fun u ↦ 𝔼 A, branch k h i F s e t u A)) + δ := by
  let o := left k l i
  have ht := hd o _ (compile k hk h i s e hf)
  rw [uniform_expand,← Finset.univ_product_univ,Finset.expect_product] at ht
  rw [oriented o s e (fun Y ↦ flag (¬ Roll.accurate k h i.val s (F Y)))]
  simp only [rate,detector,Function.comp_apply,probe,attach,observation,decide_eq_true_eq] at ht
  simp only [exchange]
  exact ht

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
