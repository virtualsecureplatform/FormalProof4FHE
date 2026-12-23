import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRetrySecurity

/-! # Exchanging fresh errors and uniform masks -/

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

/-- Only the auxiliary reduction samples this error. -/
structure Flood where
  bound : ℕ → ℕ
  enough : ∀ i, radius i ≤ bound i

def nativeFlood : Flood := ⟨wideRadius,fun i ↦
  Nat.le_mul_of_pos_left _ (by unfold GSWOneCircular.weight; positivity)⟩

def smallFlood : Flood := ⟨radius,fun _ ↦ le_rfl⟩

def Flood.sample (ρ : Flood) (i : ℕ) :=
  UniformInterval.sample (modulus i) (ρ.bound i) (retries i)

variable (ρ : Flood)
local notation "wide" => ProbComp.sampleIID (count l) (ρ.sample l)
local notation "thin" => ProbComp.sampleIID (count l) (narrow l)


theorem swap {X Y : Type} [Fintype X] [Fintype Y] (P : ProbComp X) (Q : ProbComp Y)
    (F : X → Y → ℝ) :
    expectation P (fun x ↦ expectation Q (F x)) =
    expectation Q (fun y ↦ expectation P (fun x ↦ F x y)) := by
  simp only [expectation,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem exchange {X Y : Type} [Fintype X] [Fintype Y] (P : ProbComp X)
    (F : X → Y → ℝ) :
    expectation P (fun x ↦ 𝔼 y, F x y) = 𝔼 y, expectation P (fun x ↦ F x y) := by
  simp only [expectation,Finset.mul_expect,Finset.expect_sum_comm]

theorem supported {X : Type} [Fintype X] (P : ProbComp X) {f g : X → ℝ}
    (h : ∀ x ∈ support P, f x ≤ g x) : expectation P f ≤ expectation P g := by
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ support P
  · exact mul_le_mul_of_nonneg_left (h x hx) ENNReal.toReal_nonneg
  simp [probOutput_eq_zero_of_not_mem_support hx]

theorem average_hash (P : Pad l → Pad l → (Err) → Prop) :
    (𝔼 A, 𝔼 c, expectation wide (fun u ↦ flag (P A (mixed A c) u))) ≤
    (𝔼 A, 𝔼 B, expectation wide (fun u ↦ flag (P A B u))) + mixPrice l := by
  have hh := Span.mono_E wide (fun u ↦ hashed (fun A B ↦ P A B u))
  simpa only [expectation_add,expectation_const,exchange] using hh

end Mini.Remix.Roll.Wet

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
