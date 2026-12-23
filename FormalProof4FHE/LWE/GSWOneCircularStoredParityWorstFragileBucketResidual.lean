import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileBucketDensity

/-! # Original successes confined to sparse sets of low-digit refills -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

local notation "Idx" => Fin (prime k ^ 2)

local notation "D" => depth k
local notation "Out" => Bits (N - D)
variable (E : LayoutAt depth k)
local notation "joinE" => Restriction.join E Bool

local notation "read" => unpack g PP
local notation "W" => width k
local notation "Pair" => Triangle.Index (depth k)
local notation "Z" => Orbit.Pivots (modulus k) (depth k)
local notation "spread" => Orbit.spread E g PP
local notation "extract" => Orbit.extract E g PP (Orbit.levels k)

theorem refill_stored (a : Offset k) (X : Batch k) :
    refill k E (digitsAt k E a (save X)) (preview k E a (save X)) = save X := by
  have h := refill_actual k E a (save X)
  unfold refill at h ⊢
  simp only [unpack,readView_storeTranscript] at h
  exact congrArg (fun Y ↦ save Y) h

variable (G : SignedSIS.Solver k)

def occupied (v : View k) :=
  ∀ i : Idx, ∃ a z, refillHit k i G a z v

theorem occupied_stored (X : Batch k) (h : SignedSIS.Solves k (save X) (G (save X))) :
    occupied k G (save X) := by
  intro i
  obtain ⟨a,ha⟩ := offset_exists k i (save X)
  refine ⟨a,digitsAt k (grid k i) a (save X),ha,?_⟩
  simpa only [refill_stored] using h

def rareSuccess (m : ℕ) (v : View k) :=
  SignedSIS.Solves k v (G v) ∧ occupied k G v ∧
    ¬denseRefills k (fun _ ↦ G) (id : DigitsAt k → DigitsAt k) m v

theorem split_rare (m : ℕ) :
    SignedSIS.success k G ≤ plantedMass k (rareSuccess k G m) +
      plantedMass k (denseRefills k (fun _ ↦ G) (id : DigitsAt k → DigitsAt k) m) := by
  have hh : SignedSIS.success k G ≤ plantedMass k
      (fun v ↦ SignedSIS.Solves k v (G v) ∧ occupied k G v) := by
    refine Finset.expect_le_expect fun _ _ ↦ Finset.expect_le_expect fun _ _ ↦
      Trace.mono k fun x ↦ ?_
    unfold SignedSIS.hit
    split
    next h => rw [ite_eq_left ⟨h,occupied_stored k G _ h⟩]
    split <;> norm_num
  refine hh.trans (planted_union k _ _ _ ?_)
  intro v h
  exact (em _).symm.imp_left fun hn ↦ ⟨h.1,h.2,hn⟩

theorem rare_le (m : ℕ) : plantedMass k (rareSuccess k G m) ≤ SignedSIS.success k G :=
  planted_mono k (B := fun v ↦ SignedSIS.Solves k v (G v)) (fun _ h ↦ h.1)

theorem circular_iff_rare (hl : Hard depth) (P : Polynomial ℕ) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, SignedSIS.Solver j),
      (∀ j, SignedSIS.SmallSolver j (B.eval j) (F j)) →
      negligible (fun j ↦ ENNReal.ofReal (plantedMass j (rareSuccess j (F j) (P.eval j)))) := by
  rw [SignedSIS.circular_iff (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)]
  constructor
  · intro hs B F hf
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (rare_le j _ _)) (hs B F hf)
  intro h B F hf
  have hi (j : ℕ) : Nonempty (DigitsAt j) := ⟨fun _ ↦ ⟨0,by unfold radix; positivity⟩⟩
  have hd := dense_secure hl B P (fun j _ ↦ F j)
    (fun j _ i ↦ ((hf j).2 (.inl (.inl i))).1) (α := DigitsAt) (fun _ ↦ id)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (split_rare j _ _))
    (negligible_ofReal_add (h B F hf) hd)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
