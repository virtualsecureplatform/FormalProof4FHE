import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDualBodyHybrid

/-! # Generating one helper body from a fixed secret and noise vector -/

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

theorem dot_gate {α : Type} {S : Signals α} {u q a m : ℕ} (hq : q = 2^u)
    (s : Fin m → Bool) (F : α → Fin m → ZMod q)
    (hf : ∀ i, Has S u (fun Y ↦ F Y i) a) :
    Has S u (fun Y ↦ dotProduct (binaryEmbed s) (F Y)) (m*(a+adder u)) := by
  have hg (i : Fin m) : Has S u (fun Y ↦ binaryEmbed s i * F Y i) a := by
    cases hs : s i
    · simp only [binaryEmbed,hs,Bool.false_eq_true,↓reduceIte,zero_mul]
      exact (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.constant (0 : ZMod q)).budget (Nat.zero_le _)
    simpa only [binaryEmbed,hs,↓reduceIte,one_mul] using! hf i
  simpa only [Finset.card_univ,Fintype.card_fin,dotProduct] using!
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _ hg Finset.univ

def attach (o : Fin n) (s : Secret l) (e : Err) (Y : Batch l) :=
  pair o Y.1 (observation s Y.1 e).2 Y.2

def bodyCost {α : Type} [CommSemiring α] (m u : α) :=
  m*(0+Gates.addPrice u)+0+Gates.addPrice u

def attachCost {α : Type} [CommSemiring α] (m u : α) :=
  bodyCost m u + Cell.diffCost u (bodyCost m u) 0

theorem attach_gate (o : Fin n) (s : Secret l) (e : Err) :
    BatchSize raw (width l) (attach o s e) (attachCost n (width l)) := by
  have eq : modulus l = 2^width l := by unfold modulus width; rfl
  have hx : BatchSize raw (width l) (fun X : Batch l ↦ X) 0 :=
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input
  have hu (j) : Has raw (width l) (fun Y : Batch l ↦ (observation s Y.1 e).2 j)
      (bodyCost n (width l)) :=
    plus eq (dot_gate eq s (fun Y : Batch l ↦ fun i ↦ Y.1 i j) (fun i ↦ hx.1 i j))
      (constant (e j))
  constructor
  · intro i j
    by_cases hi : i = o
    · subst i
      simp only [attach,pair,put,Matrix.of_apply,ite_true,Pi.sub_apply]
      exact (Cell.diff_gate (hu j) (hx.2 j)).budget (Nat.le_add_left _ _)
    simp only [attach,pair,put,Matrix.of_apply,ite_eq_right hi]
    exact (hx.1 i j).budget (Nat.zero_le _)
  intro j
  exact (hu j).budget (Nat.le_add_right _ _)

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
