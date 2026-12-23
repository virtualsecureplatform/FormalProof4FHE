import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitEquivalence
import FormalProof4FHE.LWE.GSWOneCircularRecovery
import FormalProof4FHE.LWE.GSWOneCircularSearchRatio

/-! # Two independent secrets conditional on the same record -/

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

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Correction.Affine.Lossy (noise flood negligible_noise)
local notation "slope" => Prod.fst (Correction.Affine.genuine k)

variable (C : Seed k)

def bucket (u : Record k) := Finset.univ.filter fun s ↦ counts k C s = u

def population (u : Record k) : ℝ := (bucket k C u).card

noncomputable def solutions (G : Algorithm k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (u : Record k) : ℝ := (witnesses k G H C E e u).card

theorem solutions_le (G : Algorithm k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (u : Record k) : solutions k G H C E e u ≤ population k C u := by
  unfold solutions population
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro s hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hs).2.1⟩

theorem solutions_nn (G : Algorithm k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (u : Record k) : 0 ≤ solutions k G H C E e u := Nat.cast_nonneg _

theorem population_pos (s : Secret k) : 0 < population k C (counts k C s) := by
  apply Nat.cast_pos.mpr
  exact Finset.card_pos.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

noncomputable def fraction (G : Algorithm k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (u : Record k) :=
  solutions k G H C E e u / population k C u

noncomputable def denseFraction (G : Algorithm k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (u : Record k) :=
  if threshold k < (witnesses k G H C E e u).card then fraction k G H C E e u else 0

/-- Conditional probability that both independent draws solve and differ. -/
noncomputable def paired (G : Algorithm k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (u : Record k) :=
  let w := solutions k G H C E e u
  w * (w - 1) / (population k C u)^2

theorem pair_bounds (G : Algorithm k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (s : Secret k) :
    let u := counts k C s
    (denseFraction k G H C E e u)^2 ≤ paired k G H C E e u + paired k G H C E e u ∧
      paired k G H C E e u ≤ fraction k G H C E e u := by
  let u := counts k C s
  have hp : 0 < population k C u := population_pos k C s
  have hw := solutions_nn k G H C E e u
  have hl := solutions_le k G H C E e u
  change (denseFraction k G H C E e u)^2 ≤ paired k G H C E e u + paired k G H C E e u ∧
    paired k G H C E e u ≤ fraction k G H C E e u
  simp only [denseFraction,paired,fraction,← add_div]
  constructor
  · split
    next h =>
      have ht : 1 ≤ threshold k := Nat.one_le_two_pow
      have hm : (2:ℝ) ≤ solutions k G H C E e u := by
        unfold solutions
        exact_mod_cast (show 2 ≤ (witnesses k G H C E e u).card by omega)
      rw [div_pow]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith
    · rw [zero_pow (by decide : 2 ≠ 0)]
      apply div_nonneg _ (sq_nonneg _)
      by_cases hz : (witnesses k G H C E e u).card = 0
      · simp [solutions,hz]
      have hm : (1:ℝ) ≤ solutions k G H C E e u := by
        unfold solutions
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      nlinarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hp) hp,pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) hw) hp.le

theorem conditional_mean (G : Algorithm k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (p : Record k → Prop) [DecidablePred p] :
    (expectation secrets fun s ↦ if solved k G H C E e s ∧ p (counts k C s) then (1:ℝ) else 0) =
    expectation secrets fun s ↦ if p (counts k C s) then fraction k G H C E e (counts k C s)
      else 0 := by
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  congr 1
  have hm : ∀ s ∈ Finset.univ, counts k C s ∈ Finset.univ := fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to (g := counts k C) hm]
  conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to (g := counts k C) hm]
  apply Finset.sum_congr rfl
  intro u _
  have he (s) (hs : s ∈ bucket k C u) : counts k C s = u := (Finset.mem_filter.mp hs).2
  trans ∑ s ∈ bucket k C u, if solved k G H C E e s ∧ p u then (1:ℝ) else 0
  · exact Finset.sum_congr rfl fun s hs ↦ by rw [he s hs]
  symm
  trans ∑ _s ∈ bucket k C u, if p u then fraction k G H C E e u else 0
  · exact Finset.sum_congr rfl fun s hs ↦ by rw [he s hs]
  by_cases h : p u
  · simp only [h,ite_true,and_true,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    have hw : (bucket k C u).filter (solved k G H C E e) = witnesses k G H C E e u := by
      simp only [bucket,Finset.filter_filter,witnesses]
    rw [hw]
    change population k C u * (solutions k G H C E e u / population k C u) = solutions k G H C E e u
    by_cases hz : population k C u = 0
    · have hh := solutions_le k G H C E e u
      have hn := solutions_nn k G H C E e u
      rw [show solutions k G H C E e u = 0 by linarith]
      simp
    exact mul_div_cancel₀ _ hz
  simp [h]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
