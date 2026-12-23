import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePackedWalk

/-! # Counting successful candidates with the same hidden record and label -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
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

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Correction.Affine.Digits
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Distinct (Seeds)
open Sampler.Gates (Generator)
open Sampler.Counting (refRate)
open Filter
open scoped Topology

variable {α : Type} [Fintype α]

noncomputable def sameCell (C : Seed k) (ℓ : Secret k → α) (ok : Secret k → Prop) (s : Secret k) :=
  Finset.univ.filter fun y ↦ counts k C y = counts k C s ∧ ℓ y = ℓ s ∧ ok y

theorem cell_count (C : Seed k) (ℓ : Secret k → α) (ok : Secret k → Prop) (b : ℕ) :
    (Finset.univ.filter fun s ↦ ok s ∧ (sameCell k C ℓ ok s).card ≤ b).card ≤
      2^Counts.charge k * Fintype.card α * b := by
  let A := Finset.univ.filter fun s ↦ ok s ∧ (sameCell k C ℓ ok s).card ≤ b
  let U := fun z : Record k × α ↦ Finset.univ.filter fun s ↦
    counts k C s = z.1 ∧ ℓ s = z.2 ∧ ok s
  let V := fun z ↦ if (U z).card ≤ b then U z else ∅
  have h : A ⊆ Finset.univ.biUnion V := by
    intro s hs
    obtain ⟨_,hs,hb⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_biUnion.mpr ⟨(counts k C s,ℓ s),Finset.mem_univ _,?_⟩
    have he : U (counts k C s,ℓ s) = sameCell k C ℓ ok s := rfl
    unfold V
    rw [he,ite_eq_left hb]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,rfl,hs⟩
  apply (Finset.card_le_card h).trans
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _z : Record k × α, b := by
      apply Finset.sum_le_sum
      intro z _
      unfold V
      split
      · assumption
      simp
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (record_card k))

theorem cell_rare (C : Seed k) (ℓ : Secret k → α) (ok : Secret k → Prop) (b : ℕ)
    (hb : 2^Counts.charge k * Fintype.card α * b * 2^k ≤ Fintype.card (Secret k)) :
    (expectation secrets fun s ↦ if ok s ∧ (sameCell k C ℓ ok s).card ≤ b
      then (1:ℝ) else 0) ≤ (1/2:ℝ)^k := by
  rw [SquaredBias.expectation_uniform_eq_sum_div,div_pow,one_pow,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (Nat.mul_le_mul_right (2^k) (cell_count k C ℓ ok b)).trans hb

variable (p : Plan k) (f : Guess k) (t d : ℕ)

def eligible (s : Secret k) (v : View k) : Prop :=
  Feedback.step k p f v s = s ∧ ∀ i ≤ t, (d:ℝ) * captured k p f i s v < 1

noncomputable def eligibleRate :=
  baseMean k fun s v ↦ if eligible k p f t d s v then 1 else 0

theorem eligible_lower :
    eligibleRate k p f t d ≤ packedRate k (maskResponse k p f) := by
  rw [packed_mean]
  apply base_mono
  intro s v
  split
  next h =>
    rw [ite_eq_left (show maskResponse k p f s v = s from h.1)]
  split <;> norm_num

theorem eligible_upper :
    packedRate k (maskResponse k p f) ≤ eligibleRate k p f t d +
      (d:ℝ) * baseMean k (captured k p f t) := by
  rw [packed_mean,eligibleRate,← base_times,base_additive]
  apply base_mono
  intro s v
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (captured_nn k p f t s v)
  by_cases hs : Feedback.step k p f v s = s
  · rw [ite_eq_left (show maskResponse k p f s v = s from hs)]
    split
    · exact le_add_of_nonneg_right hn
    next h =>
      rw [zero_add]
      unfold eligible at h
      simp only [hs,true_and] at h
      push Not at h
      obtain ⟨i,hi,hm⟩ := h
      exact hm.trans (mul_le_mul_of_nonneg_left (captured_growth k p f hi s v hs)
        (Nat.cast_nonneg _))
  rw [ite_eq_right (show maskResponse k p f s v ≠ s from hs)]
  exact add_nonneg (by split <;> norm_num) hn

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
