import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileTail

/-! # Simultaneous Hamming bounds on all corrected blocks -/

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


local notation "H" => HalfAt r k
local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

local notation "D" => depth k
local notation "Idx" => Fin (prime k ^ 2)
variable (E : LayoutAt depth k)

def blockDistance (s t : Secret k) :=
  (Finset.univ.filter fun i : Fin D ↦ s (E (.inl i)) ≠ t (E (.inl i))).card

def offCenter (s t : Secret k) : Prop :=
  (D:ℝ) * ((k:ℝ)+1) ≤ ((D:ℝ) - 2 * blockDistance k E s t)^2

theorem unusual_iff (a s : Secret k) (X : Batch k) :
    unusual k f E a (s,X) ↔ offCenter k E s (f (save (revise k E a s X))) := by
  let t := f (save (revise k E a s X))
  have he (i : Fin D) : errorSign k f E a i (s,X) =
      1 - 2 * (if s (E (.inl i)) ≠ t (E (.inl i)) then (1:ℝ) else 0) := by
    change sign (s (E (.inl i))) * sign (t (E (.inl i))) = _
    cases s (E (.inl i)) <;> cases t (E (.inl i)) <;> norm_num [sign]
  change _ ↔ offCenter k E s t
  simp only [unusual,offCenter,blockDistance,margin,he,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
    Finset.card_univ,Fintype.card_fin]

def anyBlock (a s : Secret k) (X : Batch k) : Prop :=
  ∃ i : Idx, offCenter k (grid k i) s (f (save (revise k (grid k i) a s X)))

theorem simultaneous (a : Secret k) :
    mass k (anyBlock k f a) ≤ ∑ i : Idx, rate k f (grid k i) a := by
  have he (i : Idx) : rate k f (grid k i) a =
      mass k (fun s X ↦ unusual k f (grid k i) a (s,X)) := by
    simp only [rate,freshJoint,Span.bind_E,expectation_pure,mass]
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  simp_rw [he]
  apply union_bound
  rintro s X _ ⟨i,hi⟩
  exact ⟨i,(unusual_iff k f _ _ _ _).mpr hi⟩

noncomputable def exceptionRate (a : Secret k) := mass k (anyBlock k f a)

theorem simultaneous_secure (hl : Hard depth) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (𝔼 a, exceptionRate j (F j) a)) := by
  choose L A ha using fun j ↦ worst j (F j)
  let P : Polynomial ℕ := (2 * (Polynomial.X+1)^3)^2
  refine negligible_of_le ?_ (scaled P (rate_secure hl B F hf L A))
  intro j
  apply ENNReal.ofReal_le_ofReal
  apply Finset.expect_le Finset.univ_nonempty
  intro a _
  refine (simultaneous j (F j) a).trans ?_
  refine (Finset.sum_le_sum (fun i _ ↦ ha j (grid j i) a)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (rate_nonneg j _ _ _)
  rw [Nat.cast_le]
  simp only [P,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_ofNat]
  exact (prime_bounds j).2

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
