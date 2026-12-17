import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingGates

/-! # A polynomial gate budget for the complete deterministic selector -/

open OracleComp Matrix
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
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Validation
open Correction.Affine.Rigidity.Public.Rows (accepts)

noncomputable def selectCost (L P : Polynomial ℕ) :=
  let b := shiftedCost L
  poolSize P * noiseSize P * (checkPoly b + b + 1 + 1) + 1

variable {X : Type} {Z : Signals X}

theorem selector_build (L P : Polynomial ℕ) (hf : Fits k f (L.eval k))
    (U : X → Fin ((poolSize P).eval k) → Batch k) (D H : X → Batch k)
    (hu : ∀ i, BatchSize Z W (fun x ↦ U x i) 0)
    (hd : BatchSize Z W D 0) (hh : BatchSize Z W H 0)
    (v : Fin ((noiseSize P).eval k) → Body k) (o : Fin N) :
    Builds Z {fun x ↦ selectKey k f (fun i ↦ (U x i).1) v (D x) (fun i ↦ (U x i).2) (H x) o} ((selectCost L P).eval k) := by
  let I := Fin ((poolSize P).eval k) × Fin ((noiseSize P).eval k)
  let g := fun (u : I) (x : X) ↦ f (save (shifted k (U x u.1) (H x) (v u.2)))
  have hg (u : I) (j : Fin N) : Builds Z {fun x ↦ g u x j} ((shiftedCost L).eval k) :=
    shifted_build k f L hf _ _ (hu u.1) hh (v u.2) j
  let pred := fun (u : I) (x : X) ↦ ¬(accepts k (D x) (g u x) ∧ g u x o = true)
  have ht (u : I) : Builds Z {fun x ↦ decide (pred u x)}
      ((checkPoly (shiftedCost L)).eval k + (shiftedCost L).eval k + 1) := by
    have h := combine (accepts_build k D hd _ (shiftedCost L) (hg u)) (hg u o)
      (fun a b ↦ !(a && b))
    convert h using 2
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [pred]
  have h := combine (every pred ht) (Builds.constant Z false) (fun a _ ↦ !a)
  simp only [I,Fintype.card_prod,Fintype.card_fin,add_zero] at h
  simp only [selectCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one]
  convert h using 2
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [selectKey,pred,Prod.forall,g,shifted,runList]
  exact decide_eq_true_iff

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
