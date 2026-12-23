import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountCover

/-! # Adaptive paths missing a set bit per residual column -/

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



abbrev Reads (j : ℕ) := Fin (dimension j) → Fin (count j) → Bool
abbrev TraceMap (j : ℕ) := Batch j → Reads j

variable (r : TraceMap k)

/-- Preserving the inspected entries and all bodies preserves the trace and answer. -/
def traces : Prop :=
  ∀ X A, (∀ i j, r X i j = true → A i j = X.1 i j) →
    r (A,X.2) = r X ∧ f (save (A,X.2)) = f (save X)

def missed (s : Secret k) (l : Reads k) : Prop :=
  ∀ j, I j = false → (∃ i, s i = true) → ∃ i, s i = true ∧ l i j = false

noncomputable def chooseRow (l : Reads k) : Pivot k := fun s j ↦
  if h : ∃ i, s i = true ∧ l i j = false then h.choose
  else if h : ∃ i, s i = true then h.choose else
    ⟨0,by
      simp only [dimension,RecursiveFeatureBootstrapParameters.dimension,
        RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]
      positivity⟩

theorem choose_active (l : Reads k) : active k I (chooseRow k l) := by
  intro s j _ h
  unfold chooseRow
  split
  next he => exact he.choose_spec.1
  exact h.choose_spec

theorem unchanged (X : Batch k) (s : Secret k) (h : missed k I s (r X))
    (B : Table k) (i : Fin N) (j : Fin M) (hr : r X i j = true) :
    (X.1 + sparse k I (chooseRow k (r X)) s B) i j = X.1 i j := by
  simp only [Matrix.add_apply,sparse,Matrix.of_apply]
  cases hj : I j
  · by_cases he : ∃ a, s a = true
    · have hu := h j hj he
      have hi : i ≠ hu.choose := by
        intro eq
        have := hu.choose_spec.2
        rw [← eq,hr] at this
        contradiction
      simp [chooseRow,dite_eq_left hu,hi]
    push Not at he
    simp [vecMul,dotProduct,binaryEmbed,he]
  simp

noncomputable def pathWeight (l : Reads k) (s : Secret k) (_ : Table k) (X : Batch k) :=
  if r X = l ∧ f (save X) = s then (1:ℝ) else 0

theorem path_load : boundedLoad k f (pathWeight k f r) 1 := by
  intro s B X
  by_cases h : f (save X) = s <;> simp [pathWeight,h,Finset.sum_ite_eq]

noncomputable def missedWins :=
  expectation (freshJoint k) fun x ↦ if f (save x.2) = x.1 ∧ missed k I x.1 (r x.2)
    then (1:ℝ) else 0

theorem missed_bound (hr : traces k f r) :
    missedWins k I f r ≤ coveredMass k (fun l ↦ sparse k I (chooseRow k l)) (pathWeight k f r) := by
  apply Span.mono_E
  intro x
  rw [← expectation_const ($ᵗ Table k) (if f (save x.2) = x.1 ∧ missed k I x.1 (r x.2) then (1:ℝ) else 0)]
  apply Span.mono_E
  intro B
  refine le_trans ?_ (Finset.single_le_sum (f := fun l ↦ pathWeight k f r l x.1 B
    (x.2.1 + sparse k I (chooseRow k l) x.1 B,x.2.2))
    (fun _ _ ↦ by unfold pathWeight; split <;> norm_num) (Finset.mem_univ (r x.2)))
  split
  next h =>
    obtain ⟨ha,hb⟩ := hr x.2 _ (unchanged k I r x.2 x.1 h.2 B)
    exact le_of_eq (ite_eq_left (And.intro ha (hb.trans h.1))).symm
  unfold pathWeight
  split <;> norm_num

theorem missed_secure (S : ∀ j, Finset (Fin (dimension j)))
    (P : Polynomial ℕ) (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (P.eval j))
    (hs : ∀ᶠ j in Filter.atTop, scale j ^ 4 + (S j).card ≤ dimension j)
    (hl : Hard size) (g : ∀ j, TraceMap j) (hr : ∀ j, traces j (F j) (g j)) :
    negligible (fun j ↦ ENNReal.ofReal (missedWins j (incident j (S j)) (F j) (g j))) := by
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (missed_bound j _ _ _ (hr j)))
    (covered_secure S P F hf hs hl 1
      (fun j l ↦ sparse j (incident j (S j)) (chooseRow j l)) (fun j ↦ pathWeight j (F j) (g j))
      (fun j l ↦ sparse_matches j _ _ (choose_active j _ l))
      (fun j ↦ by rw [Polynomial.eval_one]; exact path_load j _ _))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
