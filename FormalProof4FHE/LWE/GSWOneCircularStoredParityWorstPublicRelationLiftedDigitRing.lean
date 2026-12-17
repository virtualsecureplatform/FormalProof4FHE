import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitList

/-! # Ring operations on matrix entries cannot recover the secret parities -/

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

open Correction.Affine.Lossy.Interval (mask)

theorem parity_shift (y : Body k) (j : Fin M) :
    parity k (shift k (active k) y j) = 0 := by
  unfold shift mask
  split
  · rw [map_mul,map_natCast,Nat.cast_mul]
    have h : ((2:ℕ) : ZMod 2) = 0 := by decide
    rw [h,zero_mul,zero_mul]
  exact map_zero _

theorem same_public (X : Batch k) (y : Body k) (j : Fin M) (hj : active k j = false) :
    (alter k X y).2 j = X.2 j := by
  simp [alter,shift,mask,hj]

theorem same_masks (X : Batch k) (y : Body k) :
    (alter k X y).1 = X.1 := by simp [alter]

/-- Each function belongs if the low output bit is invariant when the high
digits on quadratic control bodies change. -/
def compatible : Subring (Instance k → R) where
  carrier := {f | ∀ X y, parity k (f (table k (alter k X y))) = parity k (f (table k X))}
  add_mem' := by
    intro f g hf hg X y
    simp only [Pi.add_apply,map_add,hf X y,hg X y]
  zero_mem' := fun _ _ ↦ rfl
  neg_mem' := by
    intro f hf X y
    simp only [Pi.neg_apply,map_neg,hf X y]
  mul_mem' := by
    intro f g hf hg X y
    simp only [Pi.mul_apply,map_mul,hf X y,hg X y]
  one_mem' := fun _ _ ↦ rfl

theorem constants (c : R) : (fun _ ↦ c) ∈ compatible k := fun _ _ ↦ rfl

theorem entry (j : Fin M) (i : Coord k) :
    (fun T : Instance k ↦ T j i) ∈ compatible k := by
  intro X y
  change parity k (table k (alter k X y) j i) = parity k (table k X j i)
  rcases i with _|i|i
  · simp [table,Matrix.fromCols,alter,parity_shift]
  · simp [table,Matrix.fromCols,same_masks]
  simp [table,Matrix.fromCols]

def Compatible (H : Algorithm k) :=
  ∀ i : Fin N, (fun T ↦ H T (inr (inl i))) ∈ compatible k

theorem unchanged (H : Algorithm k) (h : Compatible k H) (X : Batch k) (y : Body k) :
    result k H (alter k X y) = result k H X := by
  funext i
  have he : parity k (H (table k (alter k X y)) (inr (inl i))) =
      parity k (H (table k X) (inr (inl i))) := h i X y
  simp only [result,bitsOf,he]

theorem list_bound {r : ℕ} (G : Algorithm k) (H : Fin (r+1) → Algorithm k)
    (h : ∀ i, Compatible k (H i))
    (matchOn : ∀ X, validVec k (table k X) (G (table k X)) →
      ∃ i, result k G X = result k (H i) X) :
    success k G ≤ credit k G H := by
  rw [original,credit]
  apply Span.mono_E
  intro s
  apply Span.mono_E
  intro X
  conv_lhs => rw [← expectation_const ($ᵗ Body k) (good k G X)]
  apply Span.mono_E
  intro y
  by_cases hv : validVec k (table k X) (G (table k X))
  · obtain ⟨i,hi⟩ := matchOn X hv
    have hc : Covered k G H X y := ⟨i,hi.trans (unchanged k _ (h i) X y).symm⟩
    rw [ite_eq_left hc]
  simp [good,hv]

theorem list_secure (hl : Hard dimension) (B P : Polynomial ℕ)
    (G : ∀ j, Algorithm j) (H : ∀ j, Fin (P.eval j + 1) → Algorithm j)
    (hh : ∀ j i, FitsAll j (H j i) (B.eval j)) (h : ∀ j i, Compatible j (H j i))
    (matchOn : ∀ j X, validVec j (table j X) (G j (table j X)) →
      ∃ i, result j (G j) X = result j (H j i) X) :
    negligible (fun j ↦ ENNReal.ofReal (success j (G j))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (list_bound j _ _ (h j) (matchOn j)))
    (credit_small hl B P G H hh)

theorem compatible_secure (hl : Hard dimension) (B : Polynomial ℕ)
    (G : ∀ j, Algorithm j) (hg : ∀ j, FitsAll j (G j) (B.eval j))
    (h : ∀ j, Compatible j (G j)) :
    negligible (fun j ↦ ENNReal.ofReal (success j (G j))) :=
  list_secure hl B 0 G (fun j _ ↦ G j) (fun j _ ↦ hg j) (fun j _ ↦ h j)
    (fun _ _ _ ↦ ⟨0,rfl⟩)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
