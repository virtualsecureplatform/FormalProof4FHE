import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeGateWinner

/-! # A finite state for the remaining product coefficient -/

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


theorem gap_range (hm : 1 ≤ m) (X : starts m q) (P : T → Prop) (t : ℕ) :
    1 ≤ gap k m q P X t ∧ gap k m q P X t ≤ m := by
  by_cases hh : ∃ z, wins k m q P X t z
  · obtain ⟨z,hz⟩ := hh
    rw [(selected k m q P X (fun _ ↦ 0) t z hz).1]
    have := hz.1.1
    omega
  simp [gap,hh,hm]

noncomputable def lamp {α : Type} (P : α → Prop) := fun x ↦ decide (P x)

noncomputable def gaps (X : starts m q) (f : Family) (Y : Batch l) :=
  gap k m q (accepts k f Y) X

noncomputable def state (X : starts m q) (f : Family) (t : ℕ) : Signals (Batch l) :=
  raw ∪ Set.range fun i : Fin (m+1) ↦ lamp (fun Y ↦ carry (gaps k X f Y) t = i.val)

def transition {β : Type} [CommSemiring β] (d v a : β) :=
  (d+1)*(0+gapCost v a+1+1)

theorem lookup (hm : 1 ≤ m) (X : starts m q) {f : Family} (hf : ∀ a, Cheap k (f a) b)
    (t : ℕ) (ht : t ≤ w) (P : ℕ → ℕ → Prop) :
    Can (state k X f t) (fun Y ↦ P (carry (gaps k X f Y) t) (gaps k X f Y t))
      (transition m L b) := by
  have hl (i : Fin (m+1)) : Can (state k X f t)
      (fun Y ↦ carry (gaps k X f Y) t = i.val) 0 :=
    Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single (Or.inr ⟨i,rfl⟩)
  have hr (i : Fin (m+1)) : Can (state k X f t)
      (fun Y ↦ P i.val (gaps k X f Y t)) (gapCost L b) :=
    (gap_gate k X hf t (P i.val)).extend Set.subset_union_left
  have hh := Can.some (fun i : Fin (m+1) ↦ fun Y ↦
    carry (gaps k X f Y) t = i.val ∧ P i.val (gaps k X f Y t))
      (fun i ↦ (hl i).and (hr i))
  rw [Fintype.card_fin] at hh
  apply hh.iff
  intro Y
  have hu := (bounded k (gaps k X f Y) m hm
    (fun z _ ↦ gap_range k hm X (accepts k f Y) z) t ht).1
  constructor
  · rintro ⟨i,hi,hp⟩
    rw [hi]
    exact hp
  intro hp
  exact ⟨⟨_,Nat.lt_succ_of_le hu⟩,rfl,hp⟩

end Mini.Remix.Roll.Wet.Public.Slope.Gates

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
