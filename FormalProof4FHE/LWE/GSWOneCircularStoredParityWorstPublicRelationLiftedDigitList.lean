import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitJoint

/-! # Polynomial lists of guesses on the altered matrix -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem joint_small (hl : Hard dimension) (B : Polynomial ℕ)
    (G H : ∀ j, Algorithm j) (hh : ∀ j, FitsAll j (H j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (joint j (G j) (H j))) := by
  have he := Correction.Affine.Digits.endpoint (B := B) (fun j ↦ reader j (H j)) hl
    (fun j ↦ small j _ (hh j))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
      DiscreteGaussianTail.half_pow_negligible))
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  exact ENNReal.ofReal_le_ofReal (joint_bound j hj _ _)

variable {r : ℕ}
def Covered (G : Algorithm k) (H : Fin (r+1) → Algorithm k) (X : Batch k) (y : Body k) :=
  ∃ i, result k G X = result k (H i) (alter k X y)

noncomputable def credit (G : Algorithm k) (H : Fin (r+1) → Algorithm k) :=
  expectation ($ᵗ Secret k) fun s ↦ expectation (freshKey s) fun X ↦
    expectation ($ᵗ Body k) fun y ↦ if Covered k G H X y then good k G X else 0

theorem sum_E {α : Type} [Fintype α] [DecidableEq α] (p : ProbComp α)
    (f : Fin (r+1) → α → ℝ) :
    (∑ i, expectation p (f i)) = expectation p (fun x ↦ ∑ i, f i x) := by
  unfold expectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem credit_bound (G : Algorithm k) (H : Fin (r+1) → Algorithm k) :
    credit k G H ≤ ∑ i, joint k G (H i) := by
  unfold credit joint
  simp_rw [sum_E]
  apply Span.mono_E
  intro s
  apply Span.mono_E
  intro X
  apply Span.mono_E
  intro y
  have hn (i) : 0 ≤ agree k G (H i) X y := by
    unfold agree good
    split_ifs <;> norm_num
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ agree k G (H j) X y)
      (fun j _ ↦ hn j) (Finset.mem_univ i))
    rw [agree,ite_eq_left hi]
  exact Finset.sum_nonneg fun i _ ↦ hn i

theorem best (G : Algorithm k) (H : Fin (r+1) → Algorithm k) :
    ∃ i, credit k G H ≤ (↑(r+1 : ℕ) : ℝ) * joint k G (H i) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ joint k G (H i))
    Finset.univ_nonempty
  refine ⟨i,(credit_bound k G H).trans ?_⟩
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum hi

theorem credit_small (hl : Hard dimension) (B P : Polynomial ℕ)
    (G : ∀ j, Algorithm j) (H : ∀ j, Fin (P.eval j + 1) → Algorithm j)
    (hh : ∀ j i, FitsAll j (H j i) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (credit j (G j) (H j))) := by
  choose i hi using fun j ↦ best j (G j) (H j)
  refine negligible_of_le ?_ (scaled (P+1) (joint_small hl B G
    (fun j ↦ H j (i j)) (fun j ↦ hh j _)))
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [Polynomial.eval_add,Polynomial.eval_one]
  exact hi j

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
