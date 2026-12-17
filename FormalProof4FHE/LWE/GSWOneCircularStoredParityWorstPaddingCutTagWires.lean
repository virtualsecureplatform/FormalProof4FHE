import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutTagRisk

/-! # Boolean gates for the tag and the complementary mask -/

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

theorem mark_gate : Builds raw {fun Y : Batch l ↦ mark Y.2} 0 := by
  have hw : 0 < width l := by unfold width scale; positivity
  exact Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single
    (Set.mem_range_self ((none : Option (Fin n)),index l,(⟨0,hw⟩ : Fin (width l))))

theorem accept_gate (h : Room) (o : Fin n) (F : Rows) (x : Vec) :
    Builds raw {(build k o F x).accept} (0+(swapCost.eval k+0)+1) :=
  combine mark_gate (swap_gate k h o mark_gate) (· ^^ ·)

theorem other_gate (h : Room) (o : Fin n) (F : Rows) (x : Vec) (i : Fin N)
    {a : ℕ} (hf : Fast k (F x) a) :
    Has raw ww (fun Y ↦ -pad k x i - (F x (mirror o Y)).1 i)
      (Cell.diffCost ww 0 (ww*(swapCost.eval k+a))) := by
  have hv : Has raw ww (fun Y ↦ (F x (mirror o Y)).1 i) (ww*(swapCost.eval k+a)) := by
    simpa only [Fintype.card_fin] using! bank _
      (fun j ↦ swap_gate k h o (hf (fun y ↦ y.1 i) (Or.inr ⟨i,rfl⟩) j))
  simpa only [sub_eq_add_neg] using! plus (Gates.mod_size k) (constant (-pad k x i))
    (negate (Gates.mod_size k) hv)

theorem multiplex {f g : Batch l → Bool} {a b : ℕ}
    (hf : Builds raw {f} a) (hg : Builds raw {g} b) :
    Builds raw {fun Y ↦ if mark Y.2 then f Y else g Y} ((0+a+1)+(0+b+1)+1) := by
  have he : (fun Y : Batch l ↦ if mark Y.2 then f Y else g Y) =
      (fun Y ↦ (mark Y.2 && f Y) || (!mark Y.2 && g Y)) := by
    funext Y
    cases mark Y.2 <;> simp
  rw [he]
  exact combine (combine mark_gate hf (· && ·)) (combine mark_gate hg (fun u v ↦ !u && v)) (· || ·)

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell.Tag

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
