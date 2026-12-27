import FormalProof4FHE.LWE.GSWOneCircularBlockChoicePositions

/-! # Independent block symbols suffice for circular security -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.BlockChoice

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)


open GSWBinaryRandomization (transformTranscript)
open IntervalCover.Circuit.Gates.Decode (unpack)
open HiddenPositions (Choices reachNear Enough)
open PrecisionGates (twoWidths twoWidths_fits)
open StoredParity.Circuit.Correction.Worst (loss inverse_flip)

open SparseFlip (indicator flipped shift shift_gates randomize random_gates real_bound)
open HiddenPositions (key risk)
open ProjectionTest (label)

open FreshSphere (order)
open HiddenPositions (advice reachFar)
open SparseBlank (Applies Admissible Secure gap)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (levelRow signal_product product factor at_level at_public)

/-! ## Volume for rectangular blocks of independent choices -/

section

open CountTails (bits)

def hint (k : ℕ) := (order k/4)*(k+1)

theorem margin (k r : ℕ) (hk : 4096 ≤ k) (hg : 128 ≤ order k) (hr : r ≤ reachFar k) :
    hint k + ((bits k r+1)*twoWidths (atRoot k) + 2*k) ≤ 6*order k*(k+1) := by
  have hy := Nat.mul_le_mul (HiddenPositions.short k r hg hr) (FreshSphere.aux k hk)
  have he : 16*(order k/4 + 2)+(5*order k+40)*17 ≤ 16*(6*order k) := by omega
  have hx := Nat.mul_le_mul_right (k+1) he
  unfold hint
  nlinarith only [hx,hy]

theorem enough (k r b : ℕ) (hk : 4096 ≤ k) (hg : 128 ≤ order k) (hr : r ≤ reachFar k)
    (hb : 2^(6*order k*(k+1)) ≤ b^r) {c : ℕ} (hc : c ≤ 2^hint k) :
    Enough k (twoWidths (atRoot k)) r (b^r) c := by
  rw [Enough]
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by decide) (margin k r hk hg hr)).trans hb

def countAt (k l : ℕ) := (6*(k+1)+l-1)/l

def cells (k l : ℕ) := (k+1)^l

theorem groups (k l : ℕ) (hl : 1 ≤ l) :
    6*(k+1) ≤ l*countAt k l ∧ countAt k l ≤ reachFar k := by
  unfold countAt reachFar
  constructor
  · have := Nat.div_add_mod (6*(k+1)+l-1) l
    have := Nat.mod_lt (6*(k+1)+l-1) hl
    omega
  · rw [Nat.div_le_iff_le_mul_add_pred hl]
    have h := Nat.mul_le_mul_right (16*(k+1)) hl
    omega

theorem volume_bound (k l : ℕ) (hl : 1 ≤ l) :
    2^(6*order k*(k+1)) ≤ (cells k l)^(countAt k l) := by
  rw [cells,← pow_mul,show 6*order k*(k+1) = order k*(6*(k+1)) by ring,pow_mul]
  exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : k+1 ≠ 0)) _).trans
    (Nat.pow_le_pow_right (by omega) (groups k l hl).1)

theorem fits (k l : ℕ) (hk : 2 ≤ k) (hl : 1 ≤ l) (ht : l ≤ 4) :
    countAt k l * cells k l ≤ dimension k := by
  rw [cells,Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  by_cases hm : l = 4
  · subst l
    rw [pow_succ (k+1) 4,← mul_assoc,mul_right_comm 2]
    exact Nat.mul_le_mul_right _ (by unfold countAt; omega)
  have hg : countAt k l ≤ 6*(k+1) := by
    unfold countAt
    rw [Nat.div_le_iff_le_mul_add_pred hl]
    have h := Nat.mul_le_mul_right (6*(k+1)) hl
    omega
  have hl3 : l ≤ 3 := by omega
  refine (Nat.mul_le_mul hg (Nat.pow_le_pow_right (by omega : 0 < k+1) hl3)).trans ?_
  rw [pow_succ (k+1) 4,pow_succ (k+1) 3]
  have ht' : 6*(k+1) ≤ 2*(k+1)*(k+1) := by nlinarith
  nlinarith only [Nat.mul_le_mul_right ((k+1)^3) ht']

end

/-! ## Transferring the fresh game from independent symbols -/

section

def slots (l k : ℕ) : Draw (countAt k l) (cells k l) → Finset (Fin (dimension k)) :=
  if h : countAt k l * cells k l ≤ dimension k then support (place h) else fun _ ↦ ∅

theorem slots_eq (k l : ℕ) (hk : 2 ≤ k) (hl : 1 ≤ l) (ht : l ≤ 4) :
    slots l k = support (place (fits k l hk hl ht)) := by
  rw [slots,dite_eq_left (fits k l hk hl ht)]

theorem ready : ∀ᶠ i in atTop, 4096 ≤ i ∧ 128 ≤ order i := by
  filter_upwards [eventually_ge_atTop 4096,eventually_ge_atTop (2^128)] with i hk hg
  exact ⟨hk,Nat.le_log_of_pow_le (by decide) (by omega)⟩

theorem admissible (l : ℕ) (hl : 1 ≤ l) (ht : l ≤ 4) : Admissible (slots l) := by
  filter_upwards [ready] with i hi
  rw [slots_eq i l (by omega) hl ht]
  have : NeZero (cells i l) := ⟨by unfold cells; positivity⟩
  refine ⟨inferInstance,countAt i l,test i _ ?_⟩
  exact enough i _ _ hi.1 hi.2 (groups i l hl).2 (volume_bound i l hl) Nat.one_le_two_pow

theorem circular_iff (l : ℕ) (hl : 1 ≤ l) (ht : l ≤ 4) (h : Hard twoWidths) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (gap i (indicator ∘ slots l i) (randomize i (D i)))) :=
  SparseBlank.iff_tests (slots l) h (admissible l hl ht)

theorem sufficient (l : ℕ) (hl : 1 ≤ l) (ht : l ≤ 4) (h : Hard twoWidths)
    (hs : Secure (slots l)) : Circular :=
  SparseBlank.sufficient (slots l) h (admissible l hl ht) hs

theorem zero (hl : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (J : Type) [Fintype J] (l : ℕ)
        (a : Draw (countAt i l) (cells i l) → J)
        (D : J → ViewObserver i),
        1 ≤ l → l ≤ 4 → Fintype.card J ≤ 2^hint i →
        (∀ r, Mixture (StoredParity.Circuit.wires i) (D r) (P.eval i)) →
        (𝔼 x, SparseBlank.error i (D (a x)) (indicator (slots l i x))) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := BinaryAux.transfer twoWidths twoWidths_fits hl (SparseFlip.budget P)
  refine ⟨_,SparseBlank.price_small he,?_⟩
  filter_upwards [h,ready] with i hi hr
  intro J _ l a D h1 h2 hc hD
  rw [slots_eq i l (by omega) h1 h2]
  have : NeZero (cells i l) := ⟨by unfold cells; positivity⟩
  refine SparseBlank.sparse i P hi _ (fun x ↦ (size _ x).le) (injective _) a ?_ D hD
  rw [volume]
  exact enough i _ _ hr.1 hr.2 (groups i l h1).2 (volume_bound i l h1) hc

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockChoice
