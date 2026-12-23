import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteResidual

/-! # Parity bounds for adaptively selected hidden positions -/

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
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost sum_expect)

local notation "D" => depth k
variable (E : LayoutAt depth k) (a : Secret k)

structure Selection where
  pick : View k → Fin (k+1) ↪ Fin D
  answer : View k → Bits (k+1)

variable (u : Selection k)
local notation "J" => Fin (k+1)

def selectionCost (b : ℕ) : Prop :=
  (∀ i j, Builds (Circuit.wires k) {fun v ↦ decide (u.pick v i = j)} b) ∧
  ∀ i, Builds (Circuit.wires k) {fun v ↦ u.answer v i} b

def observed (x : Secret k × Batch k) := save (revise k E a x.1 x.2)

def selected (i : J) (x : Secret k × Batch k) :=
  sign (hiddenBits k E x.1 (u.pick (observed k E a x) i)) *
    sign (u.answer (observed k E a x) i)

def pattern (S : Finset J) (v : View k) : ↥S → Fin D := fun i ↦ u.pick v i.val

def testBias (b : ℕ) (δ : ℝ) : Prop :=
  ∀ (o : View k → Bool), Builds (Circuit.wires k) {o} b →
    ∀ T : Finset (Fin D), T.Nonempty →
    |expectation (freshJoint k) (fun x ↦ character T (hiddenBits k E x.1) *
      sign (o (observed k E a x)))| ≤ δ

theorem test_uniform (hl : Hard depth) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, (∀ j, 0 ≤ δ j) ∧ negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
      ∀ j E a, testBias j E a (P.eval j) (δ j) := by
  obtain ⟨ε,hε,hu⟩ := uniform_menu P 1 hl
  refine ⟨fun j ↦ max 0 (2*(ε j + ε j)),fun _ ↦ le_max_left _ _,?_,?_⟩
  · refine negligible_of_le ?_ (scaled 2 (negligible_ofReal_add hε hε))
    intro j
    simp [ENNReal.ofReal_max]
  intro j E a o ho T ht
  have hd : Within P j (fun v ↦ pure (o v)) := by apply point_mix; exact ho
  refine le_trans ?_ (le_max_right _ _)
  exact correlation j E o (fun Z t ↦ hu j _ hd E (fun _ ↦ Z) (fun _ ↦ t)
    (fun _ ↦ ⟨0,by simp⟩)) a (character T) (abs_character T) (balanced_character ht)

noncomputable def portion (S : Finset (Fin (k+1))) (y : ↥S → Fin D) (x : Secret k × Batch k) : ℝ :=
  if pattern k u S (observed k E a x) = y then monomial (selected k E a u) S x else 0

theorem portion_bound (S : Finset (Fin (k+1))) (y : ↥S → Fin D) {b : ℕ} (hu : selectionCost k u b) {δ : ℝ} (hd : 0 ≤ δ)
    (hb : testBias k E a ((k+1)*(b+1)+(k+1)*(b+1)+1) δ) (hs : S.Nonempty) :
    |expectation (freshJoint k) (portion k E a u S y)| ≤ δ := by
  by_cases h : ∃ v, pattern k u S v = y
  swap
  · push Not at h
    rw [show portion k E a u S y = fun _ ↦ 0 from funext fun x ↦ ite_eq_right (h _)]
    rw [expectation_const,abs_zero]; exact hd
  obtain ⟨v,hv⟩ := h
  have hp := IntervalCover.Circuit.Gates.Validation.every
    (fun (i : ↥S) (w : View k) ↦ u.pick w i.val = y i) (fun i ↦ hu.1 i.val (y i))
  have ht : Builds (Circuit.wires k) {fun w ↦ decide (pattern k u S w = y)}
      (S.card*(b+1)) := by
    simpa only [pattern,funext_iff,Fintype.card_coe] using hp
  obtain ⟨o,ho,he⟩ := signed_prod k S b (fun i X ↦ sign (u.answer (save X) i))
    (fun i ↦ ⟨_,hu.2 i,fun _ ↦ rfl⟩)
  let T := S.map (u.pick v)
  let test (c : Bool) (w : View k) := if pattern k u S w = y then o w else c
  let val (c : Bool) (x : Secret k × Batch k) :=
    character T (hiddenBits k E x.1) * sign (test c (observed k E a x))
  have hc (c : Bool) : |expectation (freshJoint k) (val c)| ≤ δ := by
    apply hb (test c) _ T hs.map
    have hn : S.card ≤ k+1 := by simpa using S.card_le_univ
    have hm := Nat.mul_le_mul_right (b+1) hn
    simpa only [test,decide_eq_true_eq] using
      (combine ht ho (fun r s ↦ if r then s else c)).budget
        (Nat.add_le_add (Nat.add_le_add hm hm) le_rfl)
  have eq : (fun x ↦ portion k E a u S y x + portion k E a u S y x) =
      fun x ↦ val true x + val false x := by
    funext x
    by_cases hx : pattern k u S (observed k E a x) = y
    · have hh : (∏ i ∈ S, sign (hiddenBits k E x.1 (u.pick (observed k E a x) i))) =
          character T (hiddenBits k E x.1) := by
        rw [character,Finset.prod_map]
        apply Finset.prod_congr rfl
        intro i hi
        rw [show u.pick (observed k E a x) i = u.pick v i from
          congrFun (hx.trans hv.symm) ⟨i,hi⟩]
      simp only [portion,hx,ite_true,monomial,selected,Finset.prod_mul_distrib,hh,val,test]
      simp only [observed,he]
      rfl
    simp [portion,hx,val,test,sign]
  have heq := congrArg (expectation (freshJoint k)) eq
  rw [expectation_add,expectation_add] at heq
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (hc true),abs_le.mp (hc false)])

theorem selected_parity {b : ℕ} (hu : selectionCost k u b) {δ : ℝ} (hd : 0 ≤ δ)
    (hb : testBias k E a ((k+1)*(b+1)+(k+1)*(b+1)+1) δ)
    (l : ℕ) (S : Finset J) (hs : S.Nonempty) (hl : S.card ≤ l) :
    |expectation (freshJoint k) (monomial (selected k E a u) S)| ≤ (D:ℝ)^l * δ := by
  have he : monomial (selected k E a u) S =
      fun x ↦ ∑ y, portion k E a u S y x := by
    funext x
    simp [portion]
  rw [he,sum_expect (freshJoint k) (fun x y ↦ portion k E a u S y x)]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun y _ ↦ portion_bound k E a u S y hu hd hb hs) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,nsmul_eq_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast depth_pos k) hl) hd

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
