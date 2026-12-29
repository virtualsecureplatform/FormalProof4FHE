import FormalProof4FHE.LWE.GSWOneCircularGroupOffsetsSecurity

/-! # Pair offsets and separation of the exterior variables -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GroupGraph
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Transversal (pick)
open GroupOffsets (clique)
open NativeHints (address)

/-! ## Single directed entries in the group comparison -/

section
variable (k : ℕ) {n : ℕ}
local notation "w" => width (FreeSet.index k)
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "I" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "Select" => Fin (FreeSet.amount k) → Fin ((2*(k+1)^4))
local notation "Layout" => Fin (FreeSet.amount k) × Fin ((2*(k+1)^4)) ↪ Fin (dimension k)

/-- The offset for one directed pair at all retained levels. -/
noncomputable def cell (i j : I) (c : Col) : R :=
  match address k c with
  | none => 0
  | some (a,b,l) =>
      if a = i ∧ b = j ∧ a ≠ b ∧ W-w ≤ l.val then (2:R)^l.val else 0

theorem diagonal (i : I) : cell k i i = 0 := by
  funext c
  unfold cell
  cases address k c with
  | none => rfl
  | some u =>
    rcases u with ⟨a,b,l⟩
    dsimp only
    have h : ¬(a = i ∧ b = i ∧ a ≠ b ∧ W-w ≤ l.val) := by
      rintro ⟨rfl,rfl,hn,_⟩
      exact hn rfl
    exact ite_eq_right h

theorem sum (A : Rows) :
    (∑ i ∈ A, ∑ j ∈ A, cell k i j) = -ActiveProducts.correction k A := by
  funext c
  cases ha : address k c with
  | none => simp [Finset.sum_apply,cell,ha,ActiveProducts.correction,IntervalBits.high]
  | some u =>
    rcases u with ⟨a,b,l⟩
    simp only [Finset.sum_apply,cell,ha,ite_and,Finset.sum_ite_irrel,
      Finset.sum_ite_eq,Finset.sum_const_zero,Pi.neg_apply,ActiveProducts.correction,
      IntervalBits.high,IntervalBits.Live]
    by_cases ha' : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hn : a ≠ b <;>
      simp [ha',hb,hn]
    split <;> simp

theorem selection (e : Layout) (x : Select) :
    (∑ i, ∑ j, cell k (e (i,x i)) (e (j,x j))) = clique k e x := by
  have ht : Function.Injective (fun i ↦ e (i,x i)) :=
    fun _ _ he ↦ congrArg Prod.fst (e.injective he)
  simp only [clique,← sum,pick,Finset.sum_image ht.injOn]

end

/-! ## Conditioning a sum of pair functions on exterior coordinates -/

section
variable {S T X B : Type}

abbrev Rest (p : S ↪ T) := {t : T // t ∉ Set.range p}

noncomputable def sides (p : S ↪ T) : S ⊕ Rest p ≃ T :=
  (Equiv.sumCongr (Equiv.ofInjective p p.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun t ↦ t ∈ Set.range p))

noncomputable def glue (p : S ↪ T) : (S → X) × (Rest p → X) ≃ (T → X) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans ((sides p).arrowCongr (Equiv.refl _))

theorem at_inner (p : S ↪ T) (x : S → X) (y : Rest p → X) (i : S) :
    glue p (x,y) (p i) = x i := by
  change (Sum.elim x y) ((sides p).symm (sides p (.inl i))) = x i
  rw [Equiv.symm_apply_apply]
  rfl

theorem at_outer (p : S ↪ T) (x : S → X) (y : Rest p → X) (i : Rest p) :
    glue p (x,y) i.val = y i := by
  change (Sum.elim x y) ((sides p).symm (sides p (.inr i))) = y i
  rw [Equiv.symm_apply_apply]
  rfl

variable [Fintype S] [Fintype T]

theorem averaging [Fintype X] [DecidableEq S] [DecidableEq T] (p : S ↪ T) (f : (T → X) → ℝ) :
    (𝔼 t, f t) = 𝔼 y : Rest p → X, 𝔼 x : S → X, f (glue p (x,y)) := by
  rw [← Fintype.expect_equiv (glue p) (fun z ↦ f (glue p z)) f (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]

variable [AddCommMonoid B]

theorem two (p : S ↪ T) (f : T → B) :
    (∑ i, f i) = (∑ i, f (p i)) + ∑ i : Rest p, f i.val := by
  rw [← (sides p).sum_comp f,Fintype.sum_sum_type]
  rfl

noncomputable def table (w : T → T → X → X → B) (t : T → X) :=
  ∑ i, ∑ j, w i j (t i) (t j)

theorem separate (p : S ↪ T) (w : T → T → X → X → B) (y : Rest p → X) :
    ∃ (z : B) (u : S → X → B), ∀ x : S → X, table w (glue p (x,y)) =
      table (fun i j ↦ w (p i) (p j)) x + (z + ∑ i, u i (x i)) := by
  refine ⟨∑ i : Rest p, ∑ j : Rest p, w i.val j.val (y i) (y j),
    fun i a ↦ (∑ j : Rest p, w (p i) j.val a (y j)) +
      ∑ j : Rest p, w j.val (p i) (y j) a,?_⟩
  intro x
  unfold table
  rw [two p]
  simp only [two p (fun j ↦ w _ j _ _),at_inner,at_outer,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ (α := Rest p)) (t := Finset.univ (α := S))]
  abel

end

end FormalProof4FHE.LWE.GSWOneCircular.GroupGraph
