import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountPeriods

/-! # A column with no small compensated period on every line -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (i : Fin (Fragile.prime k ^ 2)) (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

open Correction.Affine.Digits
open Fragile (transport eraseMap leg signedPrefix possible plantedMass)
local notation "read" => unpack (native k) (publicSamples k)
local notation "j₀" => Swap.first k

variable {L : Type} (p : View k → L) (m : ℕ)

local notation "R" => ZMod (modulus k)
local notation "cap" => (narrowPrecision k + GSWOneCircular.weight k)
variable (t : L)

def exposedLine : Prop :=
  ∃ j, baseChange k i s j ≠ 0 ∧ ¬ smallPeriod k f s p t j

def allLines (U : SignedSIS.Solver k) (v : View k) : Prop :=
  SignedSIS.Solves k v (U v) ∧
    (holdsPrefix k (signedPrefix k U) (leg k (U v)) p (p v) 0 →
      ∀ j, exposedLine k (signedPrefix k U) j (leg k (U v)) p (p v))

def zeroOffsets (_ : LinesAt k) (_ : Unit) : Body k := 0

theorem zero_match (hz : holdsPrefix k f s p t 0)
    (h : ¬exposedLine k f i s p t) :
    1 ≤ offsetChance k f i s p (zeroOffsets k) t := by
  have ha : approxHolds k f s p t (0 - baseChange k i s) := by
    apply approximate_sum k f s p t hz
    intro j hj
    by_contra hn
    exact h ⟨j,fun he ↦ hj (by simp [he]),hn⟩
  have hh (y : Unit) : approxHolds k f s p t (zeroOffsets k i y - baseChange k i s) := ha
  unfold offsetChance
  apply Finset.le_expect Finset.univ_nonempty
  intro y _
  rw [ite_eq_left (hh y)]

theorem unexposed_secure (hl : Hard depth) (B : Polynomial ℕ)
    (F : ∀ j, SignedSIS.Solver j) (hf : ∀ j, Fits j (signedPrefix j (F j)) (B.eval j))
    {T : ℕ → Type} [∀ j, Fintype (T j)] (P : ∀ j, View j → T j) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (fun v ↦
      SignedSIS.Solves j v (F j v) ∧ ¬ allLines j (P j) (F j) v))) := by
  refine negligible_of_le ?_ (solver_frequent_secure hl B 1 F hf P
    (W := fun _ _ ↦ Unit) zeroOffsets)
  intro j
  apply ENNReal.ofReal_le_ofReal
  apply Fragile.planted_mono
  rintro v ⟨hv,h⟩
  refine ⟨hv,?_⟩
  by_contra he
  apply h
  refine ⟨hv,fun hz l ↦ ?_⟩
  by_contra hno
  apply he
  refine ⟨l,?_⟩
  rw [Polynomial.eval_one,Nat.cast_one,one_mul]
  exact zero_match j _ l _ _ _ hz hno

theorem failure_all_lines (hl : Hard depth) (hc : ¬Circular) :
    ∃ (B : Polynomial ℕ) (F : ∀ j, SignedSIS.Solver j),
      (∀ j, SignedSIS.SmallSolver j (B.eval j) (F j)) ∧
      ∀ (T : ℕ → Type) [∀ j, Fintype (T j)] (P : ∀ j, View j → T j),
        ¬negligible (fun j ↦ ENNReal.ofReal (plantedMass j
          (allLines j (P j) (F j)))) := by
  obtain ⟨B,F,hf,hn⟩ := (SignedSIS.failure_iff
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)).mp hc
  refine ⟨B,F,hf,?_⟩
  intro T _ P he
  have hp (j) : Fits j (signedPrefix j (F j)) (B.eval j) :=
    fun x ↦ ((hf j).2 (.inl (.inl x))).1
  apply hn
  refine negligible_of_le ?_ (negligible_ofReal_add (unexposed_secure hl B F hp P) he)
  intro j
  apply ENNReal.ofReal_le_ofReal
  refine Fragile.planted_union j (fun v ↦ SignedSIS.Solves j v (F j v)) _ _ ?_
  intro v hv
  by_cases h : allLines j (P j) (F j) v
  · exact Or.inr h
  exact Or.inl ⟨hv,h⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
