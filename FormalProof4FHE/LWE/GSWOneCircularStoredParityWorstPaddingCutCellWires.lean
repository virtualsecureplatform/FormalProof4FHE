import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCellRate

/-! # Boolean cost of low-digit rotation -/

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

theorem trim_gate (hl : 1 ≤ l) {f : Batch l → R} {a : ℕ} (hf : Has raw bits f a) :
    Has raw bits (fun Y ↦ trim hl (f Y)) a := by
  suffices ht : Has (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires bits f) bits (fun Y ↦ trim hl (f Y)) 0 by
    simpa only [add_zero] using hf.series ht
  have hb : r*r = 2^(scale l + scale l) := by unfold radius; rw [pow_add]
  have hh (x : R) : (trim hl x).val = x.val % (r*r) := by
    rw [trim,ZMod.val_natCast_of_lt,low_val]
    exact (ZMod.val_lt _).trans_le (Nat.le_of_dvd (NeZero.pos _) (Rounded.divides hl))
  suffices ht : ∀ i : Fin bits, Builds (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires bits f)
      {fun Y ↦ (word bits (trim hl (f Y))).getLsbD i.val} 0 by
    simpa only [mul_zero] using! bank _ ht
  intro i
  by_cases hi : i.val < scale l + scale l
  · have hw : Builds (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires bits f) {fun Y ↦ (word bits (f Y)).getLsbD i.val} 0 :=
      Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single (Set.mem_range_self i)
    simpa only [word,BitVec.getLsbD_ofNat,hh,hb,Nat.testBit_mod_two_pow,decide_eq_true hi,
      Bool.true_and] using! hw
  simp only [word,BitVec.getLsbD_ofNat,hh,hb,Nat.testBit_mod_two_pow,decide_eq_false hi,
    Bool.false_and,Bool.and_false]
  exact Builds.constant _ _

def diffCost {α : Type} [CommSemiring α] (u a b : α) :=
  a + (b + u*(2*Gates.addPrice u)) + Gates.addPrice u

def rotCost {α : Type} [CommSemiring α] (u a : α) :=
  diffCost u a (a+0+Gates.addPrice u) + (a+0+Gates.addPrice u+0+Gates.addPrice u) + Gates.addPrice u

theorem diff_gate {f g : Batch l → R} {a b : ℕ}
    (hf : Has raw bits f a) (hg : Has raw bits g b) :
    Has raw bits (fun Y ↦ f Y - g Y) (diffCost bits a b) := by
  have eq : modulus l = 2^bits := by unfold modulus width; rfl
  simpa only [sub_eq_add_neg] using! plus eq hf (negate eq hg)

theorem rotate_gate (hl : 1 ≤ l) (d : U) {f : Batch l → R} {a : ℕ}
    (hf : Has raw bits f a) :
    Has raw bits (fun Y ↦ rotate hl d (f Y)) (rotCost bits a) := by
  have eq : modulus l = 2^bits := by unfold modulus width; rfl
  have ht := plus eq hf (constant (r:R))
  exact plus eq (diff_gate hf (trim_gate hl ht)) (trim_gate hl (plus eq ht (constant (d.val:R))))

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
