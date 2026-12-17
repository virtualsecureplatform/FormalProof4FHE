import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCellWires

/-! # Polynomial gate bound for rotating both bodies -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell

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


local notation "r" => radius l
local notation "U" => ZMod (radius l * radius l)
local notation "Seed" => Fin (count l) → U
attribute [local instance] Rounded.base


open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
local notation "bits" => width l

def batchCost {α : Type} [CommSemiring α] (u : α) :=
  rotCost u 0 + diffCost u (rotCost u 0) (rotCost u (diffCost u 0 0))

noncomputable def cost : Polynomial ℕ :=
  let u : Polynomial ℕ := (Polynomial.X+1)^2
  (size+1)*rowPolynomial*u*batchCost u

theorem permute_gate (hl : 1 ≤ l) (h : Room) (o : Fin n) (d : Seed)
    {G : Batch l → Bool} {a : ℕ} (hg : Builds raw {G} a) :
    Builds raw {G ∘ permute hl o d} (cost.eval k + a) := by
  have hx : BatchSize raw bits (fun X : Batch l ↦ X) 0 :=
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input
  have hy : BatchSize raw bits (permute hl o d) (batchCost bits) := by
    constructor
    · intro i j
      by_cases hi : i = o
      · subst i
        simp only [permute,pair,put,Matrix.of_apply,ite_true,Pi.sub_apply]
        exact (diff_gate (rotate_gate hl (d j) (hx.2 j))
          (rotate_gate hl (d j) (diff_gate (hx.2 j) (hx.1 o j)))).budget (Nat.le_add_left _ _)
      simp only [permute,pair,put,Matrix.of_apply,ite_eq_right hi]
      exact (hx.1 i j).budget (Nat.zero_le _)
    intro j
    exact (rotate_gate hl (d j) (hx.2 j)).budget (Nat.le_add_right _ _)
  have ht := (bundle hy).series (hg.subst (permute hl o d))
  simp only [pull,Set.image_singleton] at ht
  apply ht.budget
  have hm := poly_mono rowPolynomial h.below
  rw [rowPolynomial_eval,rowPolynomial_eval] at hm
  have hd := h.cols
  have hu := h.below
  simp only [cost,batchCost,diffCost,rotCost,Gates.addPrice,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_zero,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval,width,scale]
  gcongr

theorem cheap (hl : 1 ≤ l) (h : Room) (o : Fin n) (d : Seed)
    (F : Plans) (x : Vec) {J : Polynomial ℕ} (hf : Cheap k (F x) (J.eval k)) :
    Cheap k (plan k hl o F d x) ((cost+J).eval k) := by
  rw [Polynomial.eval_add]
  exact ⟨permute_gate k hl h o d hf.1,fun g hg i ↦ permute_gate k hl h o d (hf.2 g hg i)⟩

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
