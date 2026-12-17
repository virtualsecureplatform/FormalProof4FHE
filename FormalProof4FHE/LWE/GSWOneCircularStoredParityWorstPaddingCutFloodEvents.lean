import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFloodNoise

/-! # Trial events evaluated on one fresh batch -/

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
namespace Mini.Remix.Roll.Wet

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

variable (ρ : Flood)
local notation "wide" => ProbComp.sampleIID (count l) (ρ.sample l)
local notation "thin" => ProbComp.sampleIID (count l) (narrow l)


def shift (u : Err) (X : Batch l) : Batch l := (X.1,X.2+u)

def shifted (f : Trial k l) (u : Err) : Trial k l :=
  ⟨f.accept ∘ shift u,f.answer ∘ shift u⟩

def bad (h : Room) (j : Edge k) (F : TrialRow) (s : Secret l) (X : Batch l) :=
  ¬ accurate k h j s (F X)

def loss (h : Room) (j : Edge k) (f : Trial k l) (s : Secret l) (fallback : Prop) (X : Batch l) :=
  if f.accept X then bad k h j f.answer s X else fallback

noncomputable def rate (s : Secret l) (P : Batch l → Prop) :=
  𝔼 A, expectation wide (fun u ↦ flag (P (observation s A u)))

noncomputable def charge (h : Room) (j : Edge k) (f : Trial k l) (p : ℝ) (s : Secret l) :=
  max (rate ρ s (loss k h j f s False)) (rate ρ s (loss k h j f s True) - (1-p))

theorem independent (h : Room) (j : Edge k) (f : Trial k l) (p : ℝ) (s : Secret l) (fallback : Prop) :
    rate ρ s (loss k h j f s fallback) ≤ (1-p)*flag fallback + charge k ρ h j f p s := by
  by_cases hd : fallback
  · rw [eq_true hd,show flag True = 1 by simp [flag],mul_one]
    exact sub_le_iff_le_add'.mp (le_max_right _ _)
  rw [eq_false hd,show flag False = 0 by simp [flag],mul_zero,zero_add]
  exact le_max_left _ _

theorem actual (h : Room) (j : Edge k) (f : Trial k l) (F : TrialRow)
    (s : Secret l) (A : Pad l) (e : Err) (c : Tape) (u : Err) :
    bad k h j (replace k (shifted k f u) F c) s (observation s A e) =
    loss k h j f s (bad k h j F s (observation s A e))
      (observation s (mixed A c) (Recycle.mix e c + u)) := by
  have hm : Recycle.recycle (observation s A e) c =
      observation s (mixed A c) (Recycle.mix e c) :=
    Recycle.encode_mix (binaryEmbed s) (Recycle.rows.symm A) e c
  have hu : shift u (observation s (mixed A c) (Recycle.mix e c)) =
      observation s (mixed A c) (Recycle.mix e c + u) := by simp [shift,observation,add_assoc]
  simp only [bad,replace,shifted,Function.comp_apply,hm,hu,loss]
  split <;> rfl

end Mini.Remix.Roll.Wet

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
