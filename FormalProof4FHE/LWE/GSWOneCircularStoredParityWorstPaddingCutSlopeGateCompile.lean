import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeGateAnswer

/-! # Accumulating all digits into a single affine equation -/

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

def answerCost {β : Type} [CommSemiring β] (u d v a : β) :=
  u*(weightedCost u d v a (choiceCost u v a) + addPrice (u+u))

def totalCost {β : Type} [CommSemiring β] (u d q a : β) :=
  let v := d*q*(d*d)
  acceptCost u v a + answerCost u d v a

theorem accumulate (hm : 1 ≤ m) (X : starts m q) {f : Family} (hf : ∀ a, Cheap k (f a) b)
    (g : Port) (hg : inputPort k g) (t : ℕ) (ht : t ≤ w) :
    Has raw ww (fun Y ↦ g (build k (gaps k X f Y)
      (chosen k m q (accepts k f Y) X (answers k f Y)) t))
      (t*(weightedCost w m L b (choiceCost w L b)+adder ww)) := by
  induction t with
  | zero =>
    simp only [build,map_zero,zero_mul]
    exact Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.constant _
  | succ t ih =>
    have hh := weighted k hm X hf t (by omega) (choice_gate k X hf g hg t)
    rw [Nat.succ_mul,← add_assoc]
    simp only [build,map_add,map_nsmul]
    exact plus (mod_size k) (ih (by omega)) hh

theorem compile (hm : 1 ≤ m) (X : starts m q) {f : Family} (hf : ∀ a, Cheap k (f a) b) :
    Cheap k (trial k m q f X) (totalCost w m q b) := by
  refine ⟨(accept_gate k X hf).budget (Nat.le_add_right _ _),?_⟩
  intro g hg d
  have ha : ∃ u : Port, (u : Equation k → T) = g := by
    rcases hg with rfl|⟨i,rfl⟩
    · exact ⟨⟨⟨Prod.snd,rfl⟩,fun _ _ ↦ rfl⟩,rfl⟩
    exact ⟨⟨⟨fun y ↦ y.1 i,rfl⟩,fun _ _ ↦ rfl⟩,rfl⟩
  obtain ⟨u,rfl⟩ := ha
  have ht := accumulate k hm X hf u hg w le_rfl
  apply Builds.budget (ht.series (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single
    (Set.mem_range_self d)))
  rw [add_zero]
  exact Nat.le_add_left _ _

end Mini.Remix.Roll.Wet.Public.Slope.Gates

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
