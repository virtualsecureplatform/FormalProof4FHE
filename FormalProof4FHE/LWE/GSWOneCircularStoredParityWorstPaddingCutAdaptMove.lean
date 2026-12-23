import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRoundSecurity

/-! # Moving one live pair while keeping the zero padding fixed -/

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


def left (l : ℕ) (j : {j : Edge k // live k l j}) : Fin (dimension l) :=
  ⟨j.val.val.1.val,lt_trans j.val.property j.property⟩

def right (l : ℕ) (j : {j : Edge k // live k l j}) : Fin (dimension l) :=
  ⟨j.val.val.2.val,j.property⟩

def move (i j : Active) :=
  Pair.move (left k l i) (right k l i) (left k l j) (right k l j)

def back (h : Room) (σ : Perm) (a : Fin N) : Fin N :=
  if ha : a.val < n then Fin.castLE h.cols (σ.symm ⟨a.val,ha⟩) else a

def restore (h : Room) (σ : Perm) (y : Equation k) : Equation k :=
  (y.1 ∘ back k h σ,y.2)

def reroute (h : Room) (σ : Perm) (f : Trial k l) : Trial k l :=
  ⟨f.accept ∘ Pair.act σ,restore k h σ ∘ f.answer ∘ Pair.act σ⟩

theorem products (h : Room) (i j : Active) (s : Secret l) :
    productBit k (liftBits k h (s ∘ move k i j)) i.val =
      productBit k (liftBits k h s) j.val := by
  have hn (a : Active) : left k l a ≠ right k l a :=
    ne_of_lt (show left k l a < right k l a from a.val.property)
  obtain ⟨ha,hb⟩ := Pair.move_apply _ _ _ _ (hn i) (hn j)
  have ht (a : Active) (t : Secret l) :
      productBit k (liftBits k h t) a.val =
        (binaryEmbed t (left k l a) : Z) * binaryEmbed t (right k l a) := by
    change (binaryEmbed (liftBits k h t) (Fin.castLE h.cols (left k l a)) : Z) *
      binaryEmbed (liftBits k h t) (Fin.castLE h.cols (right k l a)) = _
    simp only [binaryEmbed,lift_at]
  simp only [ht,binaryEmbed,Function.comp_apply,move,ha,hb]

theorem restored (h : Room) (i j : Active) (s : Secret l) (y : Equation k) :
    accurate k h j.val s (restore k h (move k i j) y) =
      accurate k h i.val (s ∘ move k i j) y := by
  have ht (σ : Perm) : dotProduct (binaryEmbed (liftBits k h s)) (restore k h σ y).1 =
      dotProduct (binaryEmbed (liftBits k h (s ∘ σ))) y.1 := by
    rw [← lift_dot,← lift_dot]
    unfold dotProduct
    rw [← Equiv.sum_comp σ (fun a ↦ binaryEmbed s a *
      (restore k h σ y).1 (Fin.castLE h.cols a))]
    have he (a : Fin n) : back k h σ (Fin.castLE h.cols (σ a)) = Fin.castLE h.cols a := by
      rw [back,dite_eq_left (show (Fin.castLE h.cols (σ a)).val < n from (σ a).isLt)]
      simp
    simp only [restore,Function.comp_apply,he,binaryEmbed]
  unfold accurate residual
  rw [ht,products]
  rfl

end Mini.Remix.Roll.Wet.Public.Rounded.Adaptive

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
