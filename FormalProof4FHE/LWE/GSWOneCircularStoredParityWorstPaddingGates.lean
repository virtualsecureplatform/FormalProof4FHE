import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingEquivalence

/-! # Boolean circuits for adding a hint and testing candidates -/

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
open Correction.Affine.Rigidity.Public.Rows (accepts rows index available)

variable {X : Type} {Z : Signals X}

def shifted (U H : Batch k) (v : Y) := (U.1+H.1,U.2+H.2+v)

noncomputable def shiftedCost (L : Polynomial ℕ) :=
  let w := (Polynomial.X+1)^2
  let u := w*(4*w+2)
  (size+1)*rowPolynomial*w*(u+u)+L

theorem shifted_build (L : Polynomial ℕ) (hf : Fits k f (L.eval k))
    (U H : X → Batch k) (hu : BatchSize Z W U 0) (hh : BatchSize Z W H 0)
    (v : Y) (j : Fin N) :
    Builds Z {fun x ↦ f (save (shifted k (U x) (H x) v)) j} ((shiftedCost L).eval k) := by
  have hmod : modulus k = 2^W := by unfold modulus; rfl
  let g := fun x ↦ shifted k (U x) (H x) v
  have he : BatchSize Z W g (adder W + adder W) := by
    constructor
    · intro a b
      exact (plus hmod (hu.mask a b) (hh.mask a b)).budget (by omega)
    intro a
    simpa only [zero_add,add_zero] using!
      plus hmod (plus hmod (hu.body a) (hh.body a)) (constant (v a))
  have hb : pull (fun x ↦ save (g x)) S = pull g raw := by
    unfold StoredParity.Circuit.wires stored pull
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  have h := (hf j).subst (fun x ↦ save (g x))
  rw [hb] at h
  simp only [shiftedCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,size_eq,rowPolynomial_eval]
  simpa only [pull,Set.image_singleton] using! (bundle he).series h

theorem accepts_build (D : X → Batch k) (hd : BatchSize Z W D 0) (G : X → Secret k)
    (L : Polynomial ℕ) (hg : ∀ j, Builds Z {fun x ↦ G x j} (L.eval k)) :
    Builds Z {fun x ↦ decide (accepts k (D x) (G x))} ((checkPoly L).eval k) := by
  have h := every (fun j x ↦ (LatticeCrypto.centeredRepr
    ((D x).2 (index k j) - Plain.linear (native k) (publicSamples k) (D x).1 (G x) (index k j))).natAbs ≤
      wideRadius k) (fun j ↦ interval (show modulus k = 2^W by unfold modulus; rfl) (Plain.residue (native k) (publicSamples k)
        (show modulus k = 2^W by unfold modulus; rfl) hd hg (index k j)) (wideRadius k))
  rw [Fintype.card_fin] at h
  have hm : rows k ≤ M := (available k).trans (by unfold count errorCount; omega)
  rw [check_eval]
  convert h.budget (Nat.mul_le_mul_right _ hm) using 2
  funext x
  exact decide_eq_decide.mpr Iff.rfl
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
