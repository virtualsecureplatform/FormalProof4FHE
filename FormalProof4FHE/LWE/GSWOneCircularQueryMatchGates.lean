import FormalProof4FHE.LWE.GSWOneCircularQueryOrbitBalanced

/-! # Polynomial circuits to match a short query with one fixed mask -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QueryMatch
open Finset
open RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Worst.Padding
open FreeSet (aux rounds)
open PublicRefresh (row put)
open DigitRound (chop)
open HelperEntropy (high)
open QueryCharacter (small quantum)
open PrecisionBudget (span)
open QueryOrbit (Match prior fiber)
open QueryTransfer (query)

/-! ## Conjunctions and universal tests for table circuits -/

section

variable {X : Type} {S : Signals X} {m l : ℕ}

theorem both {P Q : X → Prop} [∀ x, Decidable (P x)] [∀ x, Decidable (Q x)]
    (hp : Builds S {fun x ↦ decide (P x)} m)
    (hq : Builds S {fun x ↦ decide (Q x)} l) :
    Builds S {fun x ↦ decide (P x ∧ Q x)} (m+l+1) := by
  exact combine hp hq (· && ·)

theorem all {I : Type} [Fintype I] (P : I → X → Prop) [∀ i x, Decidable (P i x)]
    (hp : ∀ i, Builds S {fun x ↦ decide (P i x)} m) :
    Builds S {fun x ↦ decide (∀ i, P i x)} (Fintype.card I*(m+1+1)+1) := by
  have hn (i : I) : Builds S {fun x ↦ decide (¬ P i x)} (m+1) := by
    simpa only [decide_not,add_zero] using combine (hp i) (.constant S false) (fun a _ ↦ !a)
  have he := combine (table_or (fun i x ↦ ¬ P i x) hn) (.constant S false) (fun a _ ↦ !a)
  rw [add_zero] at he
  convert he using 2
  funext x
  rw [Bool.eq_iff_iff]
  simp

end

/-! ## Circuits for occurrence counts in the high digits of a query -/

section

variable (k : ℕ)
local notation "Tr" => IntervalTriangle.Table k
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "L" => span k
local notation "r₀" => rounds k
local notation "Mask" => Fin (aux k) → ZMod (QueryCharacter.small k)
local notation "Q" => ZMod (QueryCharacter.small k)
local notation "ArSum" => Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum
local notation "C" => QueryOrbit.count

def read (c : Col) (X : Tr) : Mask :=
  fun i ↦ chop (quantum k) (small k) ((row k c X).1 i)

theorem take_high (a : Q) : chop (quantum k) (small k) (high (QueryCharacter.split k) a) = a := by
  simpa only [ZMod.val_zero,Nat.cast_zero,zero_add] using
    DigitRound.chop_join (QueryCharacter.split k) (0:ZMod (quantum k)) a

theorem read_put (c : Col) (X : Tr) (A : Mask) (y : Q) :
    read k c (put k c X (query k A y)) = A := by
  funext i
  rw [read,PublicRefresh.read]
  exact take_high k _

theorem radix : p = 2^w := by unfold modulus; rfl

theorem fits (hr : 16 ≤ r₀) : d < p := by
  have hh : 2*r₀ ≤ w := by
    have := (GateGrowth.span_large k hr).1
    exact (Nat.mul_le_mul_right r₀ (by omega : 2 ≤ L)).trans (FreeSet.below k)
  rw [radix]
  exact (GateGrowth.dimension_bound k hr).2.trans_le (Nat.pow_le_pow_right (by decide) hh)

def letterCost (m : ℕ) := m*2 + 1

theorem letter (c : Col) (i : I) (a : Q) :
    Builds W {fun X ↦ decide (read k c X i = a)} (letterCost w) := by
  have h := CoarseRefresh.project k rfl rfl (QueryCharacter.joins k)
    (QueryCharacter.split k) ((PublicRefresh.read_cost k c).1 i)
  have hh := QuerySingle.equal (radix k) h (constant (high (QueryCharacter.split k) a))
  have he (x y : Q) : high (QueryCharacter.split k) x = high (QueryCharacter.split k) y ↔ x = y :=
    ⟨fun e ↦ (take_high k x).symm.trans
      ((congrArg (chop (quantum k) (small k)) e).trans (take_high k y)),congrArg _⟩
  convert hh using 2
  funext X
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  exact (he _ _).symm
  rfl

def tally (A : Mask) (a : Q) (S : Finset I) := (S.filter (fun i ↦ A i = a)).card

theorem tally_full (A : Mask) (a : Q) : tally k A a univ = C A a := rfl

theorem tally_before (A : Mask) (a : Q) (i : I) :
    tally k A a (Iio i) = QueryOrbit.rank A a i := by
  simp only [tally,QueryOrbit.rank,prior,fiber]
  congr 1
  ext j
  simp [and_comm]

def tallyCost (l m : ℕ) := l * (m * (letterCost m+1) + adder m)

theorem tally_word (c : Col) (a : Q) (S : Finset I) :
    Has W w (fun X ↦ (tally k (read k c X) a S : R)) (tallyCost d w) := by
  have hu (i : I) := QuerySingle.filter_word (constant («w» := w) (1:R)) (letter k c i a)
  have hh := ArSum (radix k) _ hu S
  simp only [sum_boole,add_zero] at hh
  apply hh.budget
  exact Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (Fintype.card_fin d))

def compareCost (l m : ℕ) := m * (tallyCost l m + 1 + 1) + 1

theorem counted (hr : 16 ≤ r₀) (c : Col) (a : Q) (S : Finset I)
    (m : ℕ) (hm : m ≤ d) :
    Builds W {fun X ↦ decide (tally k (read k c X) a S = m)} (compareCost d w) := by
  have h := QuerySingle.equal (radix k) (tally_word k c a S) (constant (m:R))
  have he (A : Mask) : (tally k A a S:R) = m ↔ tally k A a S = m := by
    refine ⟨fun e ↦ ?_,congrArg _⟩
    have ht : tally k A a S < p :=
      ((card_le_univ _).trans_eq (Fintype.card_fin d)).trans_lt (fits k hr)
    simpa only [ZMod.val_natCast_of_lt ht,ZMod.val_natCast_of_lt (hm.trans_lt (fits k hr))]
      using congrArg ZMod.val e
  simp only [he,add_zero] at h
  exact h

end

/-! ## Selecting the matching coordinate and checking the histogram -/

section

variable (k : ℕ)
local notation "Tr" => IntervalTriangle.Table k
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "r₀" => rounds k
local notation "Mask" => Fin (aux k) → ZMod (QueryCharacter.small k)
local notation "Q" => ZMod (QueryCharacter.small k)
local notation "C" => QueryOrbit.count

def agrees (c : Col) (B : Mask) (X : Tr) := C (read k c X) = C B

def selects (c : Col) (B : Mask) (i j : I) (X : Tr) :=
  agrees k c B X ∧ Match (read k c X) B i j

theorem bound (B : Mask) (a : Q) : C B a ≤ d :=
  (QueryOrbit.count_le B a).trans_eq (Fintype.card_fin _)

def agreeCost (l m v : ℕ) := v * (compareCost l m + 1 + 1) + 1

theorem equality (hr : 16 ≤ r₀) (c : Col) (B : Mask) :
    Builds W {fun X ↦ decide (agrees k c B X)} (agreeCost d w (small k)) := by
  have he := all (fun a X ↦ C (read k c X) a = C B a)
    (fun a ↦ counted k hr c a univ _ (bound k B a))
  rw [ZMod.card] at he
  unfold agreeCost
  convert he using 2
  funext X
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  exact funext_iff

def selectCost (l m v : ℕ) := agreeCost l m v + (letterCost m + compareCost l m + 1) + 1

theorem found (hr : 16 ≤ r₀) (c : Col) (B : Mask) (i j : I) :
    Builds W {fun X ↦ decide (selects k c B i j X)} (selectCost d w (small k)) := by
  have hh : QueryOrbit.rank B (B j) j ≤ d := (QueryOrbit.rank_lt rfl).le.trans (bound k B (B j))
  have he := counted k hr c (B j) (Iio i) _ hh
  have ht := both (equality k hr c B) (both (letter k c i (B j)) he)
  unfold selectCost
  convert ht using 2
  funext X
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  simp only [selects,Match,tally_before]

end

/-! ## A common polynomial bound for acceptance and selection -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "r₀" => rounds k
local notation "Mask" => Fin (aux k) → ZMod (QueryCharacter.small k)

noncomputable def work : Polynomial ℕ :=
  let a := Tangent.Clique.Direct.Flip.Original.size
  let b := (Polynomial.X+1)^2
  let v := 128*(Polynomial.X+1)
  let e := b*2+1
  let h := a * (b * (e+1) + b*(4*b+2))
  let r := b * (h+1+1)+1
  v*(r+1+1)+1+(e+r+1)+1

theorem work_eval :
    work.eval k = selectCost (dimension k) (width k) (128*(k+1)) := by
  simp only [work,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,
    Polynomial.eval_pow,Polynomial.eval_one,Tangent.Clique.Direct.Flip.Original.size_eq]
  rfl

theorem polynomial (hr : 16 ≤ r₀) : selectCost d w (small k) ≤ work.eval k := by
  have hd := IntervalTriangle.room k
  have hw := (IntervalTriangle.widths k).2.2
  have hv : small k ≤ 128*(k+1) := (QueryCharacter.bounds k hr).2.trans
    (Nat.mul_le_mul_left _ ((Nat.log_le_self _ _).trans (Nat.log_le_self _ _)))
  rw [work_eval]
  unfold selectCost agreeCost compareCost tallyCost letterCost adder
  gcongr

theorem accept (hr : 16 ≤ r₀) (c : Col) (B : Mask) :
    Builds W {fun X ↦ decide (agrees k c B X)} (work.eval k) := by
  apply (equality k hr c B).budget
  apply le_trans _ (polynomial k hr)
  unfold selectCost
  omega

theorem select (hr : 16 ≤ r₀) (c : Col) (B : Mask) (i j : I) :
    Builds W {fun X ↦ decide (selects k c B i j X)} (work.eval k) :=
  (found k hr c B i j).budget (polynomial k hr)

end

end FormalProof4FHE.LWE.GSWOneCircular.QueryMatch
