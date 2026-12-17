import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveSecurity

/-! # Unrestricted recovery outside a transcript prediction in the selective game -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (narrow k)
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open scoped Classical
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)

def joint := do
  let H ← $ᵗ HType
  let C ← $ᵗ CType
  let E ← Z
  let B ← $ᵗ AType
  let s ← $ᵗ Secret k
  let e ← ProbComp.sampleIID M (fresh k)
  return (s,save (mix k I (C*H+E) B,
    joinBody k I ((binaryEmbed s ᵥ* C) ᵥ* H) (binaryEmbed s ᵥ* B) +
      e + signal (native k) (publicSamples k) s))

theorem rate_eq :
    rate k I f = expectation (joint k I) (fun x ↦ if f x.2 = x.1 then (1:ℝ) else 0) := by
  have h : game k I f = joint k I >>= fun x ↦ pure (decide (f x.2 = x.1)) := by
    simp only [game,indexedGame,joint,Correction.Affine.Lossy.check,bind_assoc,pure_bind]
  rw [rate,h,PartialSearch.event]
  simp only [probOutput_pure,apply_ite ENNReal.toReal,ENNReal.toReal_one,
    ENNReal.toReal_zero,true_eq_decide_iff]

noncomputable def missed (p : Guess k) :=
  expectation (joint k I) fun x ↦ if f x.2 = x.1 ∧ p x.2 ≠ x.1 then (1:ℝ) else 0

theorem miss_bounds (p : Guess k) : missed k I f p ≤ rate k I f ∧
    rate k I f ≤ missed k I f p + rate k I p := by
  rw [rate_eq,rate_eq k I p,missed,← expectation_add]
  constructor <;> apply Span.mono_E <;> intro x <;> split_ifs <;> grind

variable {T : ℕ → Type} [∀ j, Fintype (T j)] (r : ℕ → ℕ)
    (obs : ∀ j, Batch j → T j) (G : ∀ j, T j → Plan j (r j))
    (decode : ∀ j, T j → Secret j)
    (hp : ∀ j, partialRead j (publicOnly j) (obs j) (G j))
    (hr : ∀ᶠ j in Filter.atTop, r j + j ≤ scale j ^ 5)

def predictor (j : ℕ) : Guess j := fun v ↦ decode j (obs j (raw j v))

include hp hr in
theorem prediction_small :
    negligible (fun j ↦ ENNReal.ofReal (rate j (publicOnly j) (predictor obs decode j))) := by
  refine negligible_of_eventuallyLE ?_
    (Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle.scaled
      (IntervalCover.Circuit.Gates.samples+1) DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [hr] with j hj
  apply ENNReal.ofReal_le_ofReal
  refine (rate_bound j _ _ (obs j) (G j) (decode j) (hp j)
    (by intro X; simp only [predictor,raw,GSWMixedStoredView.readView_storeTranscript])
    (U := Unit) (fun _ ↦ ()) (fun _ ↦ 0) (public_zero j)).trans ?_
  refine estimate j (u := 0) (by simp) ?_
  have hn : dimension j = 2 * scale j ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  omega

include hp hr in
theorem circular_iff_missed (hl : Hard size) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal
        (missed j (publicOnly j) (F j) (predictor obs decode j))) := by
  have hn := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl
  rw [circular_iff_oneWay hn]
  constructor
  · intro h B F hf
    refine negligible_of_le ?_ (negligible_ofReal_add (transfer hl B publicOnly F hf) (h B F hf))
    intro j
    apply ENNReal.ofReal_le_ofReal
    exact (miss_bounds j _ _ _).1.trans (sub_le_iff_le_add.mp
      (by rw [abs_sub_comm]; exact le_abs_self _))
  intro h B F hf
  refine negligible_of_le ?_ (negligible_ofReal_add (transfer hl B publicOnly F hf)
    (negligible_ofReal_add (h B F hf) (prediction_small r obs G decode hp hr)))
  intro j
  apply ENNReal.ofReal_le_ofReal
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans (add_le_add le_rfl (miss_bounds j _ _ _).2)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
