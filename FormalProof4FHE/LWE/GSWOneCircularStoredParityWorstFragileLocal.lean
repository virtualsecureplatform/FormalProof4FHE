import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileFeedback

/-! # Local certificates allowing a growing number of errors -/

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

/-- Only the output bits on this line need to be controlled. -/
def localCertificate (d : ℕ) (X : Batch k) (i : Idx) (T : Finset (Fin M)) : Prop :=
  ∀ Y : Batch k, Y.1 = X.1 → (∀ j ∈ T, Y.2 j = X.2 j) →
    blockDistance k (grid k i) (f (save X)) (f (save Y)) ≤ d

def localCover (d c : ℕ) (X : Batch k) : Prop :=
  ∃ (T : Finset (Fin M)) (i : Idx) (U : Finset (Fin N)),
    localCertificate k f d X i T ∧ covers k T i U ∧ U.card ≤ allowance k c

theorem block_le (E : LayoutAt depth k) (s t : Secret k) :
    blockDistance k E s t ≤ distance k t s := by
  unfold blockDistance distance
  apply Finset.card_le_card_of_injOn (fun i ↦ E (.inl i))
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm (Finset.mem_filter.mp hi).2⟩
  intro i _ j _ h
  exact Sum.inl.inj (E.injective h)

theorem local_of_covered (d c : ℕ) (X : Batch k)
    (h : covered k f d (allowance k c) X) : localCover k f d c X := by
  obtain ⟨T,i,U,ht,hc,hu⟩ := h
  exact ⟨T,i,U,fun Y hm hb ↦ (block_le k _ _ _).trans (ht Y hm hb),hc,hu⟩

def room (d : ℕ) : Prop :=
  2*(d:ℝ) + Real.sqrt ((D:ℝ)*((k:ℝ)+1)) ≤ D

theorem away {d : ℕ} (hr : room k d) (E : LayoutAt depth k) (s t : Secret k)
    (h : blockDistance k E s t ≤ d) : offCenter k E s t := by
  have he : (blockDistance k E s t:ℝ) ≤ (d:ℝ) := by exact_mod_cast h
  unfold room at hr
  have hp : Real.sqrt ((D:ℝ)*((k:ℝ)+1)) ≤ (D:ℝ) - 2 * blockDistance k E s t := by
    linarith
  exact (Real.sq_sqrt (by positivity : 0 ≤ (D:ℝ)*((k:ℝ)+1))).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hp 2)

theorem local_stop {d : ℕ} (hr : room k d) (c : ℕ) (X : Batch k)
    (h : localCover k f d c X) :
    ¬ responsive k f (((Polynomial.X+1)^c).eval k) X := by
  obtain ⟨T,i,U,ht,hc,hu⟩ := h
  apply not_lt.mpr
  have hh : 2^U.card ≤ ((Polynomial.X+1)^c).eval k :=
    (Nat.pow_le_pow_right (by decide) hu).trans (cost k c)
  have hp : 0 ≤ feedback k f X := by
    apply Finset.expect_nonneg
    intro a _
    split <;> norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (by exact_mod_cast hh :
    (2:ℝ)^U.card ≤ (((Polynomial.X+1)^c).eval k:ℕ)) hp)
  apply guess_bound k U (f (save X))
  intro a ha
  refine ⟨i,away k hr _ _ _ (ht _ rfl ?_)⟩
  intro j hj
  simp only [revise,Pi.sub_apply,preserve k T i U hc a _ ha j hj,sub_zero]

theorem quarter (hk : 3 ≤ k) : room k (D / 4) := by
  have hn : (4:ℝ) * ((k:ℝ)+1) ≤ D := by
    unfold depth scale
    push_cast
    have : (3:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hd : 4 * ((D / 4 : ℕ):ℝ) ≤ D := by
    exact_mod_cast Nat.mul_div_le D 4
  have hs : Real.sqrt ((D:ℝ)*((k:ℝ)+1)) ≤ D / (2:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (D:ℝ))]⟩
  unfold room
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
