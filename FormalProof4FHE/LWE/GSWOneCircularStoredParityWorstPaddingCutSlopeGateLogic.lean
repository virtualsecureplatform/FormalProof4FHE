import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeSecurity

/-! # Boolean operations for the scalar trial selector -/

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


variable {α : Type} {S : Signals α} {P Q : α → Prop} {a : ℕ}

def Can (S : Signals α) (P : α → Prop) (a : ℕ) :=
  Builds S {fun x ↦ decide (P x)} a

theorem Can.const (p : Prop) : Can S (fun _ ↦ p) 0 :=
  Builds.constant _ _

theorem Can.iff (hp : Can S P a) (he : ∀ x, P x ↔ Q x) : Can S Q a :=
  (show P = Q from funext (fun x ↦ propext (he x))) ▸ hp

theorem Can.and (hp : Can S P a) (hq : Can S Q b) :
    Can S (fun x ↦ P x ∧ Q x) (a+b+1) := by
  unfold Can at *
  simpa using combine hp hq (· && ·)

theorem Can.or (hp : Can S P a) (hq : Can S Q b) :
    Can S (fun x ↦ P x ∨ Q x) (a+b+1) := by
  unfold Can at *
  simpa using combine hp hq (· || ·)

theorem Can.neg (hp : Can S P a) : Can S (fun x ↦ ¬P x) (a+1) := by
  unfold Can at *
  simpa using combine hp (Builds.constant S false) (fun x _ ↦ !x)

theorem Can.some {I : Type} [Fintype I] (F : I → α → Prop) (hf : ∀ i, Can S (F i) a) :
    Can S (fun x ↦ ∃ i, F i x) (Fintype.card I * (a+1)) :=
  by
    unfold Can
    convert table_or F hf using 2
    funext x
    exact decide_eq_decide.mpr Iff.rfl

theorem Can.extend {U : Signals α} (hp : Can S P a) (hs : S ⊆ U) : Can U P a := by
  unfold Can at *
  simpa only [zero_add] using (Builds.wires hs).series hp

theorem choice_count (m q : ℕ) : Fintype.card (Choice m q) = m*q*(m*m) := by
  simp only [Choice,Fintype.card_prod,Fintype.card_fin]

end Mini.Remix.Roll.Wet.Public.Slope.Gates

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
