import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeGateMagnitude

/-! # Reading a word of the selected difference -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Gates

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


variable {m q b : ℕ}
local notation "L" => (m*q*(m*m))
local notation "Test" f:arg Y:arg => accepts k f Y


open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
local notation "Port" => Equation k →+ T
local notation "sWidth" => (w+w)

def inputPort (g : Port) :=
  (g : Equation k → T) = Prod.snd ∨ ∃ i, (g : Equation k → T) = fun y ↦ y.1 i

def diffCost {β : Type} [CommSemiring β] (z a : β) :=
  z*a+(z*a+z*(2*addPrice z))+addPrice z

def choiceCost {β : Type} [CommSemiring β] (u v a : β) :=
  let z := u+u
  v*(z*(winCost v a+diffCost z a+1)+addPrice z)

theorem word_input {f : Family} (hf : ∀ a, Cheap k (f a) b)
    (g : Port) (hg : inputPort k g) (a : T) :
    Has raw ww (fun Y ↦ g (answers k f Y a)) (ww*b) := by
  simpa only [Fintype.card_fin] using! bank _ ((hf a).2 g hg)

theorem diff_gate {f : Family} (hf : ∀ a, Cheap k (f a) b)
    (g : Port) (hg : inputPort k g) (a c : T) :
    Has raw ww (fun Y ↦ g (answers k f Y a) - g (answers k f Y c)) (diffCost ww b) := by
  have hh := plus (mod_size k) (word_input k hf g hg a)
    (negate (mod_size k) (word_input k hf g hg c))
  simpa only [sub_eq_add_neg,diffCost,addPrice,scaleCost,adder] using hh

theorem choice_gate (X : starts m q) {f : Family} (hf : ∀ a, Cheap k (f a) b)
    (g : Port) (hg : inputPort k g) (t : ℕ) :
    Has raw ww (fun Y ↦ g (chosen k m q (accepts k f Y) X (answers k f Y) t))
      (choiceCost w L b) := by
  have hs (z : Choice m q) := mask_value k (wins_gate k X hf t z)
    (diff_gate k hf g hg (point k t (X z.1) z.2.2.val) (point k t (X z.1) z.2.1.val))
  have ht := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum (mod_size k) _ hs Finset.univ
  simpa only [chosen,map_sum,map_sub,apply_ite g,map_zero,Finset.card_univ,choice_count,
    choiceCost,addPrice,adder] using! ht

end Mini.Remix.Roll.Wet.Public.Slope.Gates

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
