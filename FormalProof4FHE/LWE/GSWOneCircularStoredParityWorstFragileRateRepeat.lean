import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileRateMatrix

/-! # Repeated solution of the same planted matrix under corrected controls -/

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


local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

local notation "Idx" => Fin (prime k ^ 2)

abbrev Attempts := Fin (prime k ^ 2) → SignedSIS.Solver k
variable (J : Attempts k)

def again (v : View k) (s a : Secret k) : Prop :=
  ∃ i : Idx, SignedSIS.Solves k (corrected k v s a i) (J i (corrected k v s a i))

def repeatable (m : ℕ) (v : View k) : Prop :=
  ∃ y, SignedSIS.Solves k v y ∧
    1 ≤ (m:ℝ) * (𝔼 a, if again k J v (leg k y) a then (1:ℝ) else 0)

def initial : Fin k ↪ Fin (depth k) :=
  Fin.castLEEmb (by unfold depth scale; nlinarith)

def initialTags : Tags k := selection k (fun _ ↦ initial k)

def attemptReaders : Readers k := fun i ↦
  outputTag k (signedPrefix k (J i)) (initialTags k) i

theorem repeatable_or (m : ℕ) (v : View k) (h : repeatable k J m v) :
    ambiguous k v ∨ predictable k (initialTags k) (attemptReaders k J) m v := by
  by_cases ha : ambiguous k v
  · exact Or.inl ha
  obtain ⟨y,hy,hr⟩ := h
  right
  refine ⟨y,hy,hr.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  apply Finset.expect_le_expect
  intro a _
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    let w := corrected k v (leg k y) a i
    have hv : SignedSIS.Solves k v (J i w) := by
      exact ⟨hi.1,hi.2.1,by rw [← matrix_fixed k v (leg k y) a i]; exact hi.2.2⟩
    have he : leg k y = leg k (J i w) := by
      by_contra hn
      exact ha ⟨y,_,hy,hv,hn⟩
    split
    · exact le_rfl
    next hn =>
      apply False.elim
      apply hn
      refine ⟨i,?_⟩
      exact congrArg (fun t ↦ initialTags k i (hiddenBits k (grid k i) t)) he
  split <;> norm_num

def EfficientAttempts (b : ℕ) :=
  ∀ i, Fits k (signedPrefix k (J i)) b

theorem repeatable_secure (hl : Hard depth) (B P : Polynomial ℕ) (A : ∀ j, Attempts j)
    (he : ∀ j, EfficientAttempts j (A j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (repeatable j (A j) (P.eval j)))) := by
  have hh := predictable_secure hl B P initialTags (fun j ↦ attemptReaders j (A j))
    (fun j _ ↦ select_balanced (initial j))
    (fun j i l ↦ he j i (grid j i (.inl (initial j l))))
  refine negligible_of_le ?_ (negligible_ofReal_add ambiguous_negligible hh)
  exact fun j ↦ ENNReal.ofReal_le_ofReal (planted_union j _ _ _ (repeatable_or j _ _))

def isolated (G : SignedSIS.Solver k) (m : ℕ) (v : View k) : Prop :=
  SignedSIS.Solves k v (G v) ∧ ¬repeatable k J m v

theorem split_success (G : SignedSIS.Solver k) (m : ℕ) :
    SignedSIS.success k G ≤ plantedMass k (isolated k J G m) + plantedMass k (repeatable k J m) :=
  planted_union k (fun v ↦ SignedSIS.Solves k v (G v)) _ _ fun v h ↦
    (em (repeatable k J m v)).symm.imp_left (fun hn ↦ ⟨h,hn⟩)

theorem isolated_le (G : SignedSIS.Solver k) (m : ℕ) :
    plantedMass k (isolated k J G m) ≤ SignedSIS.success k G := by
  refine Finset.expect_le_expect fun _ _ ↦ Finset.expect_le_expect fun _ _ ↦ Trace.mono k fun _ ↦ ?_
  unfold SignedSIS.hit
  split
  next h => rw [ite_eq_left h.1]
  split <;> norm_num

theorem circular_iff_isolated (hl : Hard depth) :
    Circular ↔ ∀ (B : Polynomial ℕ) (G : ∀ j, SignedSIS.Solver j),
      (∀ j, SignedSIS.SmallSolver j (B.eval j) (G j)) →
      ∃ (Q P : Polynomial ℕ) (A : ∀ j, Attempts j),
        (∀ j, EfficientAttempts j (A j) (Q.eval j)) ∧
        negligible (fun j ↦ ENNReal.ofReal (plantedMass j
          (isolated j (A j) (G j) (P.eval j)))) := by
  rw [SignedSIS.circular_iff (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)]
  constructor
  · intro hs B G hg
    refine ⟨B,1,fun j _ ↦ G j,fun j _ i ↦ ((hg j).2 (.inl (.inl i))).1,?_⟩
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (isolated_le j _ _ _)) (hs B G hg)
  intro h B G hg
  obtain ⟨Q,P,A,ha,hn⟩ := h B G hg
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (split_success j _ _ _))
    (negligible_ofReal_add hn (repeatable_secure hl Q P A ha))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
