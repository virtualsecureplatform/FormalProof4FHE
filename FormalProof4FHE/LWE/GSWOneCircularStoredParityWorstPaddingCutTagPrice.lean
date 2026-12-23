import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutTagWires

/-! # A polynomial-size compiler without mask or acceptance hypotheses -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell.Tag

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

local notation "Rows" => (Fin (dimension l) → T) → Batch l → Equation k

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

noncomputable def price (J : Polynomial ℕ) :=
  let u := 2*(Polynomial.X+1 : Polynomial ℕ)
  let v := u+u
  0+(swapCost+0)+1+J+((0+(Cell.diffCost v 0 (v*(swapCost+J))+0)+1)+(0+J+1)+1)

theorem compile (hk : 1 ≤ k) (h : Room) (o : Fin n) (F : Rows) (x : Vec)
    {J : Polynomial ℕ} (hf : Fast k (F x) (J.eval k)) :
    Cheap k (build k o F x) ((price J).eval k) := by
  have he : (price J).eval k = 0+(swapCost.eval k+0)+1+J.eval k+
      ((0+(Cell.diffCost ww 0 (ww*(swapCost.eval k+J.eval k))+0)+1)+(0+J.eval k+1)+1) := by
    rw [Disclosure.Selective.Counts.high_width k hk,scale]
    simp only [price,Cell.diffCost,Gates.addPrice,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_X]
  rw [he]
  refine ⟨(accept_gate k h o F x).budget (by omega),?_⟩
  intro g hg d
  rcases hg with rfl|⟨i,rfl⟩
  · exact (hf Prod.snd (Or.inl rfl) d).budget (by omega)
  have ht := (other_gate k h o F x i hf).series
    (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single (Set.mem_range_self d))
  have hm := multiplex ht (hf (fun y ↦ y.1 i) (Or.inr ⟨i,rfl⟩) d)
  simp only [build,mask,apply_ite (word ww),apply_ite (fun y : BitVec ww ↦ y.getLsbD d.val)]
  exact hm.budget (Nat.le_add_left _ _)

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell.Tag

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
