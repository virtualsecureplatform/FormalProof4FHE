import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountSparse

/-! # Weighted covers of successful paths with bounded overlap -/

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

local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k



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


local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)


variable {L : Type} [Fintype L]
    (T : L → Shift k) (w : L → Secret k → Table k → Batch k → ℝ)
    (m : ℕ)

def boundedLoad : Prop :=
  ∀ s B X, (∑ l, w l s B X) ≤ (m:ℝ) * if f (save X) = s then (1:ℝ) else 0

noncomputable def coveredMass :=
  expectation (freshJoint k) fun x ↦ expectation ($ᵗ Table k) fun B ↦
    ∑ l, w l x.1 B (x.2.1 + T l x.1 B,x.2.2)

theorem shift_sum (s : Secret k) (B : Table k) (ht : ∀ l, matchesMask k I (T l)) :
    (expectation (key s) fun X ↦ ∑ l, w l s B (X.1 + T l s B,X.2)) =
    (expectation (key s) fun X ↦ ∑ l, w l s B (X.1 + mix k I 0 B,X.2)) := by
  unfold expectation
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := Batch k))]
  exact Finset.sum_congr rfl fun l _ ↦ shift_same k s (w l s B) _ _ (ht l s B)

theorem covered_bound (ht : ∀ l, matchesMask k I (T l)) (hw : boundedLoad k f w m) :
    coveredMass k T w ≤ (m:ℝ) * shiftedWins k f (fun _ ↦ mix k I 0) := by
  simp only [coveredMass,shiftedWins,freshJoint,Span.bind_E,expectation_pure]
  rw [← expectation_const_mul]
  apply Span.mono_E
  intro s
  rw [swap,swap (key s) ($ᵗ Table k),← expectation_const_mul]
  apply Span.mono_E
  intro B
  rw [shift_sum k I T w s B ht,← expectation_const_mul]
  exact Span.mono_E _ fun X ↦ hw s B _

variable (S : ∀ j, Finset (Fin (dimension j)))
    (P : Polynomial ℕ) (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (P.eval j))
    (hs : ∀ᶠ j in Filter.atTop, scale j ^ 4 + (S j).card ≤ dimension j)

include hs hf in
theorem covered_secure (hl : Hard size) (Q : Polynomial ℕ)
    {Labels : ℕ → Type} [∀ j, Fintype (Labels j)]
    (Y : ∀ j, Labels j → Shift j)
    (W : ∀ j, Labels j → Secret j → Table j → Batch j → ℝ)
    (ht : ∀ j l, matchesMask j (incident j (S j)) (Y j l))
    (hw : ∀ j, boundedLoad j (F j) (W j) (Q.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (coveredMass j (Y j) (W j))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (covered_bound j _ _ _ _ _ (ht j) (hw j)))
    (scaled Q (shifted_secure S P F hf hs hl
      (fun j _ ↦ mix j (incident j (S j)) 0) (fun _ _ _ ↦ rfl)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
