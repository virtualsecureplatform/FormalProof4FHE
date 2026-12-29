import FormalProof4FHE.LWE.GSWOneCircularPairMarkersCount

/-! # Charging the first shifted level of each pair -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairMarkers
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
open ReverseCube (weights)

open UniformCharge (eval shift)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open PairPacking (Meets)

/-! ## From certificates on responses to weights on translations -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Obs" => HelperEntropy.Observation k
local notation "sets" => PositiveSet.sets k
local notation "Pair" => Fin (dimension k) × Fin (dimension k)

/-- The data available without charge and the additional data for a pair. -/
structure Reads (U V : Type) where
  free : Obs → U
  pair : Obs → Pair → V
  fixed : ∀ x A, free (x + (-shift k) A) = free x
  outside : ∀ x (A : ↥sets) p, ¬ Meets A.val p → pair (x + (-shift k) A) p = pair x p

variable {U V : Type} (r : Reads k U V) (D : Fin (dimension k) × Fin (dimension k) → ViewObserver k)

noncomputable def price (y x : Obs) :=
  ∑ p : Pair, if r.pair x p ≠ r.pair y p then eval k (D p) y else 0

def Covers (F : offer) :=
  ∀ y x, r.free x = r.free y → eval k F x ≠ eval k F y → 1 ≤ price k r D y x

theorem step (y x : Obs) (A : ↥sets) :
    price k r D y (x + (-shift k) A) ≤
      price k r D y x + UniformCharge.weight k (tag k) D y A := by
  rw [sum,price,price,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  have h : 0 ≤ eval k (D p) y := ENNReal.toReal_nonneg
  by_cases hp : Meets A.val p
  · rw [ticket,ite_eq_left hp,one_mul]
    split_ifs <;> linarith
  · rw [r.outside x A p hp,ticket,ite_eq_right hp,zero_mul,add_zero]

theorem nonneg (y : Obs) (A : ↥sets) : 0 ≤ UniformCharge.weight k (tag k) D y A := by
  unfold UniformCharge.weight weights
  exact Finset.sum_nonneg fun _ _ ↦ (show 0 ≤ eval k _ y from ENNReal.toReal_nonneg)

theorem valid (F : offer) (h : Covers k r D F) :
    UniformCharge.Valid k (tag k) D F := by
  intro y
  refine ⟨fun x ↦ if r.free x = r.free y then price k r D y x else 1,
    by simp [price],?_,?_,?_⟩
  · intro A
    exact nonneg k D y A
  · intro x A
    simp only [r.fixed]
    split
    · exact step k r D y x A
    · exact le_add_of_nonneg_right (nonneg k D y A)
  intro x hx
  dsimp only
  split
  · exact h y x (by assumption) (sub_ne_zero.mp hx)
  · exact le_rfl

end

/-! ## Free fields and one full reference word per pair -/

section
variable (k : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "Obs" => HelperEntropy.Observation k
local notation "sets" => PositiveSet.sets k
local notation "Col" => Fin (count k)

def start : Level := ⟨W - w,by
  change W - w < W
  exact Nat.sub_lt (by unfold width scale; positivity) (by unfold width scale; positivity)⟩

def first (i j : I) : Col :=
  levelRow k (min i j,(max i j).succ) (start k)

theorem reference (A : ↥sets) (i j : I) :
    ActiveProducts.correction k A.val (first k i j) =
      if Meets A.val (i,j) then -((2:R)^(W-w)) else 0 := by
  rcases le_total i j with h|h
  · simp [first,min_eq_left h,max_eq_right h,ActiveProducts.pair,start,Meets]
    congr 1
  simp [first,min_eq_right h,max_eq_left h,ActiveProducts.pair,start,Meets]
  congr 1
  apply propext
  rw [eq_comm (a := j) (b := i)]
  tauto

/-- At the first shifted level, keep the word scaled by 2^(W-(W-w)).
At the other shifted levels subtract the corresponding multiple. -/
noncomputable def residual (v : Y) (c : Col) : R :=
  match NativeHints.address k c with
  | none => v c
  | some (i,j,l) =>
    if i ≠ j ∧ W-w ≤ l.val then
      if c = first k i j then (2:R)^(W-(W-w)) * v c
      else v c - (2:R)^(l.val-(W-w)) * v (first k i j)
    else v c

theorem vanishes : (2:R)^(W-(W-w)) * (2:R)^(W-w) = 0 := by
  rw [← pow_add,Nat.sub_add_cancel (Nat.sub_le _ _)]
  have he : (2:R)^W = ↑(modulus k) := by
    rw [show (2:R) = ↑(2:ℕ) by simp,← Nat.cast_pow]
    exact congrArg (Nat.cast : ℕ → R) (show 2^W = modulus k by unfold modulus; rfl)
  rw [he,ZMod.natCast_self]

theorem identical (v : Y) (A : ↥sets) :
    residual k (v + ActiveProducts.correction k A.val) = residual k v := by
  funext c
  unfold residual
  cases ha : NativeHints.address k c with
  | none => simp [ActiveProducts.correction,IntervalBits.high,ha]
  | some a =>
    rcases a with ⟨i,j,l⟩
    have he : ActiveProducts.correction k A.val c =
        if Meets A.val (i,j) ∧ W-w ≤ l.val then -((2:R)^l.val) else 0 := by
      simp [ActiveProducts.correction,IntervalBits.high,ha,IntervalBits.Live,Meets]
    by_cases ht : Meets A.val (i,j) ∧ W-w ≤ l.val
    · rw [ite_eq_left ht] at he
      dsimp only
      have hh : i ≠ j ∧ W-w ≤ l.val := ⟨ht.1.2.2,ht.2⟩
      rw [ite_eq_left hh,ite_eq_left hh]
      split
      next hc =>
        rw [hc,Pi.add_apply,reference,ite_eq_left ht.1,mul_add,mul_neg,vanishes,neg_zero,add_zero]
      rw [Pi.add_apply,he,Pi.add_apply,reference,ite_eq_left ht.1,mul_add,mul_neg,
        ← pow_add,Nat.sub_add_cancel ht.2]
      abel
    rw [ite_eq_right ht] at he
    dsimp only
    rw [Pi.add_apply,he,add_zero]
    by_cases hh : Meets A.val (i,j)
    · have hd : ¬ (i ≠ j ∧ W-w ≤ l.val) := fun h ↦ ht ⟨hh,h.2⟩
      rw [ite_eq_right hd,ite_eq_right hd]
    rw [Pi.add_apply,reference,ite_eq_right hh,add_zero]

noncomputable def stored : Reads k Obs R where
  free x := (x.1,residual k x.2)
  pair x p := x.2 (first k p.1 p.2)
  fixed x A := by
    change (x.1 + -0,residual k (x.2 + - -ActiveProducts.correction k A.val)) = _
    rw [neg_zero,add_zero,neg_neg,identical]
  outside x A p hp := by
    change (x.2 + - -ActiveProducts.correction k A.val) (first k p.1 p.2) = _
    rw [neg_neg,Pi.add_apply,reference,ite_eq_right hp,add_zero]

end

end FormalProof4FHE.LWE.GSWOneCircular.PairMarkers
