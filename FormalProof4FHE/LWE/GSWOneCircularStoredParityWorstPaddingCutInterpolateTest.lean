import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutInterpolatePlant

/-! # Checking the prescribed product coefficient directly -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation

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

def always (F : TrialRow) : Trial k l := ⟨fun _ ↦ true,F⟩

theorem cheap {F : TrialRow} {a : ℕ} (hf : Fast k F a) :
    Cheap k (always k F) a :=
  ⟨(Builds.constant _ true).budget (Nat.zero_le _),hf⟩

noncomputable def probe (h : Room) (i : Active) (s : Secret l) (F : TrialRow) (Y : Batch l) :=
  decide (¬ Roll.accurate k h i.val s (F Y))

def testCost {α : Type} [CommSemiring α] (m u a : α) :=
  let v := phaseCost m u a+0+Gates.addPrice u+u
  v+v+1

theorem probe_gate (hk : 1 ≤ k) (h : Room) (i : Active) (s : Secret l)
    {F : TrialRow} {a : ℕ} (hf : Fast k F a) :
    Builds raw {probe k h i s F} (testCost n ww a) := by
  let S := liftBits k h s
  have hg := plus (Gates.mod_size k) (phase_gate k h s (cheap k hf))
    (constant (-((D:T)*bit k S i.val)))
  have ht := high_gate k hg (tolerance k)
  have he : probe k h i s F = fun Y ↦ decide (¬ (mag (residue k h s (always k F) Y +
      -((D:T)*bit k S i.val))).natAbs ≤ tolerance k) := by
    funext Y
    apply decide_eq_decide.mpr
    rw [Roll.accurate,Slope.target k hk]
    have hd : residue k h s (always k F) Y = phase k S (F Y) :=
      congrArg (fun z ↦ (F Y).2 - z) (lift_dot k h s (F Y).1)
    rw [hd,sub_eq_add_neg]
  rw [he]
  exact ht

theorem routed (hk : 1 ≤ k) (h : Room) (i : Active) (s : Secret l)
    {F : TrialRow} {a : ℕ} (hf : Fast k F a) :
    Builds raw {probe k h i s F ∘ orient (left k l i) (s (left k l i))}
      (swapCost.eval k+testCost n ww a) := by
  cases s (left k l i)
  · exact (probe_gate k hk h i s hf).budget (Nat.le_add_left _ _)
  exact swap_gate k h _ (probe_gate k hk h i s hf)

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
