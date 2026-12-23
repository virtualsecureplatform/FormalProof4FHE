import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSharingRisk

/-! # Polynomial cost of swapping candidate bodies -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing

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
open Rounded.Adaptive (left right)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

noncomputable def swapCost : Polynomial ℕ :=
  let u : Polynomial ℕ := (Polynomial.X+1)^2
  (size+1)*rowPolynomial*u*(u*(2*(u*(4*u+2)))+u*(4*u+2))

theorem swap_gate (h : Room) (o : Fin n) {G : Batch l → Bool} {a : ℕ}
    (hg : Builds raw {G} a) : Builds raw {G ∘ mirror o} (swapCost.eval k+a) := by
  have hx : BatchSize raw (width l) (fun X : Batch l ↦ X) 0 :=
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input
  have eq : modulus l = 2^width l := by unfold modulus width; rfl
  have hy : BatchSize raw (width l) (mirror o)
      (scaleCost (width l)+adder (width l)) := by
    constructor
    · intro i j
      by_cases hi : i = o
      · simpa only [mirror,flipRow,Equiv.coe_fn_mk,Matrix.of_apply,hi,ite_true,zero_add] using!
          (negate eq (hx.1 o j)).budget
            (Nat.le_add_right (0+scaleCost (width l)) (adder (width l)))
      simpa [mirror,flipRow,hi] using! (hx.1 i j).budget
        (Nat.zero_le (scaleCost (width l)+adder (width l)))
    intro j
    simpa only [zero_add,mirror,Pi.sub_apply,sub_eq_add_neg] using!
      plus eq (hx.2 j) (negate eq (hx.1 o j))
  have ht := (bundle hy).series (hg.subst (mirror o))
  simp only [pull,Set.image_singleton] at ht
  apply ht.budget
  have hm := poly_mono rowPolynomial h.below
  rw [rowPolynomial_eval,rowPolynomial_eval] at hm
  have hd := h.cols
  have hl := h.below
  simp only [swapCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval,
    scaleCost,adder,width,scale]
  gcongr


end Mini.Remix.Roll.Wet.Public.Slope.Sharing

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
