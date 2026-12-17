import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDualBodyPhase

/-! # Compiling the error test for a pair of candidate bodies -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual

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

def check (h : Room) (o : Fin n) (s : Secret l) (f : Trial k l) (Y : Batch l) :=
  joint k o f Y && decide (¬ (mag (residue k h s f Y)).natAbs ≤ rootFactor k)

theorem check_eq (h : Room) (o : Fin n) (s : Secret l) (F : Plans) (x : Vec) (Y : Batch l) :
    (check k h o s (F x) Y = true) = miss k h o F s Y x := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq]; rfl

def checkCost {α : Type} [CommSemiring α] (m u a b : α) :=
  a+(b+a)+1+((phaseCost m u a+u)+(phaseCost m u a+u)+1)+1

theorem check_gate (h : Room) (o : Fin n) (s : Secret l) {f : Trial k l} {a : ℕ}
    (hf : Cheap k f a) :
    Builds raw {check k h o s f} (checkCost n ww a (swapCost.eval k)) :=
  combine (combine hf.1 (swap_gate k h o hf.1) (· && ·))
    (high_gate k (phase_gate k h s hf) (rootFactor k)) (· && ·)

noncomputable def price (J : Polynomial ℕ) :=
  let u := (Polynomial.X+1 : Polynomial ℕ)^2
  let v := 2*(Polynomial.X+1 : Polynomial ℕ)
  (size+1)*rowPolynomial*u*attachCost size u + checkCost size (v+v) J swapCost

theorem compile (hk : 1 ≤ k) (h : Room) (o : Fin n) (s : Secret l) (e : Err)
    {f : Trial k l} {J : Polynomial ℕ} (hf : Cheap k f (J.eval k)) :
    Builds raw {check k h o s f ∘ attach o s e} ((price J).eval k) := by
  have ht := (bundle (attach_gate o s e)).series ((check_gate k h o s hf).subst (attach o s e))
  simp only [pull,Set.image_singleton] at ht
  apply ht.budget
  have hm := poly_mono rowPolynomial h.below
  rw [rowPolynomial_eval,rowPolynomial_eval] at hm
  have hd := h.cols
  have hu := h.below
  rw [Disclosure.Selective.Counts.high_width k hk]
  simp only [price,attachCost,bodyCost,checkCost,phaseCost,Cell.diffCost,Gates.addPrice,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_zero,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval,width,scale]
  gcongr

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
