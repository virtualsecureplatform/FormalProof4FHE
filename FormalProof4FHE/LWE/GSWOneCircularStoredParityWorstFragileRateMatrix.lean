import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileRateSolution

/-! # Invariance and uniqueness of the signed SIS prefix -/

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

open Correction.Affine.Digits.Relation (instanceView)
local notation "read" => unpack g PP

def corrected (v : View k) (s a : Secret k) (i : Idx) :=
  save (revise k (grid k i) a s (read v))

theorem table_match (v w : View k) (hm : (read v).1 = (read w).1)
    (hb : ∀ j, (read v).2 (TopBit.row k j) = (read w).2 (TopBit.row k j)) :
    BinaryMatrix.table k v = BinaryMatrix.table k w := by
  simp only [BinaryMatrix.table,hm,hb]

theorem matrix_fixed (v : View k) (s a : Secret k) (i : Idx) :
    SignedSIS.matrix k (corrected k v s a i) = SignedSIS.matrix k v := by
  have hz (j : Fin (TopBit.length k)) : residual k (grid k i) a s (TopBit.row k j) = 0 := by
    by_contra hn
    have ht := (support_pair k i a s _ hn).1
    rw [TopBit.row,Avoid.touches,Fin.addCases_left] at ht
    contradiction
  refine congrArg (SignedSIS.augment k) (table_match k _ _ ?_ ?_)
  · simp only [corrected,unpack,readView_storeTranscript,revise]
  intro j
  simp only [corrected,unpack,readView_storeTranscript,revise,Pi.sub_apply,hz,sub_zero]

def ambiguous (v : View k) : Prop :=
  ∃ y z, SignedSIS.Solves k v y ∧ SignedSIS.Solves k v z ∧ leg k y ≠ leg k z

theorem valid_leg (hk : 1 ≤ k) (v : View k) (y) (h : SignedSIS.Solves k v y) :
    Correction.Affine.Digits.Relation.Valid k v (leg k y) :=
  (BinaryMatrix.projection k hk v _).mp ⟨_,rfl,SignedSIS.extract k hk v y h⟩

theorem ambiguous_bound (hk : 1 ≤ k) :
    plantedMass k (ambiguous k) ≤ Correction.Affine.Digits.Relation.error k := by
  apply Finset.expect_le Finset.univ_nonempty
  intro A _
  rcases (Fibers.solutions k A).eq_empty_or_nonempty with h|h
  · simp [Fibers.above,h,Correction.Affine.Digits.Relation.error]
    positivity
  apply Finset.expect_le h
  intro s hs
  refine le_trans ?_ (Correction.Affine.Digits.Relation.cost k hk s (Finset.mem_filter.mp hs).2.1)
  apply Trace.mono
  intro X
  have hp : 0 ≤ Fingerprint.failures k s X.1 X.2 :=
    Finset.sum_nonneg fun _ _ ↦ by unfold TopBit.miss; split <;> norm_num
  refine le_trans ?_ (le_add_of_nonneg_right hp)
  split
  next ha =>
    obtain ⟨y,z,hy,hz,hne⟩ := ha
    have aux (w) (hw : SignedSIS.Solves k (instanceView k s A X) w) (hn : leg k w ≠ s) :=
      Fingerprint.pay k s _ X.1 X.2 hn
        ((Correction.Affine.Digits.Relation.valid k s _ A X).mp (valid_leg k hk _ w hw)).2
    by_cases he : leg k y = s
    · exact aux z hz (fun eq ↦ hne (he.trans eq.symm))
    exact aux y hy he
  exact Fingerprint.nn k s X.1 X.2

theorem ambiguous_negligible :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (ambiguous j))) := by
  refine negligible_of_eventuallyLE ?_ Correction.Affine.Digits.Relation.error_negligible
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  exact ENNReal.ofReal_le_ofReal (ambiguous_bound j hj)

theorem planted_union (A B C : View k → Prop) (h : ∀ v, A v → B v ∨ C v) :
    plantedMass k A ≤ plantedMass k B + plantedMass k C := by
  simp only [plantedMass,Fibers.conditioned,Fibers.above,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun _ _ ↦ Finset.expect_le_expect fun _ _ ↦ ?_
  simp only [Conditional.mean,← Finset.sum_add_distrib,← mul_add]
  apply Finset.sum_le_sum
  intro X _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  split
  next ha => rcases h _ ha with hb|hc <;> simp [*] <;> split <;> norm_num
  split_ifs <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
