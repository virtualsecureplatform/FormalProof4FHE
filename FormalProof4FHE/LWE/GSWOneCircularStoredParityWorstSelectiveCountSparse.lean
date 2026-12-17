import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountShift

/-! # Changing one active entry per residual column -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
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


open IntervalCover.Circuit.Gates (samples)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
open scoped Classical



open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWMixedStoredView
local notation "read" => unpack (native k) (publicSamples k)



open Fragile (freshJoint)
open Correction.Affine.Rigidity.Public (swap)


abbrev Pivot (j : ℕ) := Secret j → Fin (count j) → Fin (dimension j)

def active (p : Pivot k) : Prop :=
  ∀ (s : Secret k) j, I j = false → (∃ i, s i = true) → s (p s j) = true

variable (p : Pivot k)

/-- The table is only a source of coins. Each residual column changes in at most one place. -/
def sparse : Shift k := fun s B ↦ Matrix.of fun i j ↦
  if I j then 0 else if i = p s j then (binaryEmbed s ᵥ* B) j else 0

theorem sparse_matches (hp : active k I p) : matchesMask k I (sparse k I p) := by
  intro s B
  rw [vec_mix,vecMul_zero]
  funext j
  cases hj : I j
  · by_cases h : ∃ i, s i = true
    · have hh := hp s j hj h
      simp [sparse,hj,joinBody,vecMul,dotProduct,mul_ite,binaryEmbed,hh]
    push Not at h
    simp [vecMul,dotProduct,binaryEmbed,h,joinBody,hj]
  simp [sparse,hj,joinBody,vecMul,dotProduct]

/-- This test uses only the decoder's answer to determine the positions to change. -/
noncomputable def again (X : Batch k) :=
  let t := f (save X)
  expectation ($ᵗ Table k) fun B ↦
    if f (save (X.1 + sparse k I p t B,X.2)) = t then (1:ℝ) else 0

variable (m : ℕ)

noncomputable def isolated :=
  expectation (freshJoint k) fun x ↦
    if f (save x.2) = x.1 ∧ (m:ℝ) * again k I f p x.2 < 1 then (1:ℝ) else 0

theorem isolated_bounds :
    isolated k I f p m ≤ wins k f ∧ wins k f ≤ isolated k I f p m +
      (m:ℝ) * shiftedWins k f (sparse k I p) := by
  simp only [wins_joint,isolated,shiftedWins]
  constructor
  · apply Span.mono_E
    intro x
    split_ifs <;> grind
  rw [← expectation_const_mul,← expectation_add]
  apply Span.mono_E
  intro x
  have hn : 0 ≤ (m:ℝ) * expectation ($ᵗ Table k) (fun B ↦
      if f (save (x.2.1 + sparse k I p x.1 B,x.2.2)) = x.1 then (1:ℝ) else 0) :=
    mul_nonneg (by positivity) (nonneg_mean _ (fun _ ↦ by split <;> norm_num))
  by_cases h : f (save x.2) = x.1
  · simp only [again,h,true_and,ite_true]
    split
    · exact le_add_of_nonneg_right hn
    next ht => rw [zero_add]; exact le_of_not_gt ht
  simpa only [h,false_and,ite_false,zero_add] using hn

variable (S : ∀ j, Finset (Fin (dimension j)))
    (hs : ∀ᶠ j in Filter.atTop, scale j ^ 4 + (S j).card ≤ dimension j)
    (a : ∀ j, Pivot j) (ha : ∀ j, active j (incident j (S j)) (a j))

include hs ha in
theorem circular_iff_isolated (hl : Hard size) (Q : Polynomial ℕ) :
    Circular ↔ ∀ (B : Polynomial ℕ) (G : ∀ j, Guess j), (∀ j, Fits j (G j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal
        (isolated j (incident j (S j)) (G j) (a j) (Q.eval j))) := by
  have hn := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl
  rw [circular_iff_oneWay hn]
  constructor
  · intro h B G hg
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (isolated_bounds j _ _ _ _).1) (h B G hg)
  intro h B G hg
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal
    (isolated_bounds j _ (G j) (a j) (Q.eval j)).2)
    (negligible_ofReal_add (h B G hg) (scaled Q (shifted_secure S B G hg hs hl
      (fun j ↦ sparse j _ (a j)) (fun j ↦ sparse_matches j _ _ (ha j)))))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
