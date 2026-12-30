import FormalProof4FHE.LWE.GSWOneCircularQueryMatchGates

/-! # Routing a fixed circuit through a coordinate matching with polynomial cost -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QueryRoute
open Matrix Finset
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Worst.Padding
open FreeSet (aux rounds)
open OnePairPhase (Cost)
open PublicRefresh (put)
open QueryOrbit (Match)
open QueryTransfer (query)
open OnePairPhase (Cost)
open QueryMatch (agrees selects)

/-! ## A relabeling circuit with a blank output outside the selected class -/

section

variable (k : ℕ)
local notation "Tr" => IntervalTriangle.Table k
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Mask" => Fin (aux k) → ZMod (QueryCharacter.small k)
local notation "C" => QueryOrbit.count
local notation "Perm" => Equiv.Perm (Fin (aux k))

noncomputable def before (c : Col) (B : Mask) (X : Tr) : Tr :=
  (Matrix.of fun j l ↦ if l = c then 0 else
    ∑ i, if selects k c B i j X then X.1 i l else 0,
   fun l ↦ if l = c then 0 else X.2 l)

noncomputable def after (c : Col) (B : Mask) (X : Tr) (Y : Row) : Row :=
  (fun i ↦ ∑ j, if selects k c B i j X then Y.1 j else 0,
   if agrees k c B X then Y.2 else 0)

noncomputable def run (c : Col) (B : Mask) (V : Map) : Map :=
  fun X ↦ after k c B X (V (before k c B X))

def reorder (e : Perm) (X : Tr) : Tr :=
  (Matrix.of fun j l ↦ X.1 (e.symm j) l,X.2)

def restore (e : Perm) (Y : Row) : Row := (Y.1 ∘ e,Y.2)

theorem success (c : Col) (X : Tr) {A B : Mask} (he : C A = C B) :
    agrees k c B (put k c X (query k A 0)) := by
  rw [agrees,QueryMatch.read_put,he]

theorem wire (c : Col) (X : Tr) {A B : Mask} (he : C A = C B) {e : Perm}
    (hm : ∀ i j, Match A B i j ↔ e i = j) (i j : I) :
    selects k c B i j (put k c X (query k A 0)) ↔ e i = j := by
  rw [selects,and_iff_right (success k c X he),QueryMatch.read_put,hm]

theorem feed (c : Col) (X : Tr) {A B : Mask} (he : C A = C B) {e : Perm}
    (hm : ∀ i j, Match A B i j ↔ e i = j) :
    before k c B (put k c X (query k A 0)) = put k c (reorder k e X) 0 := by
  apply Prod.ext
  · ext j l
    simp only [before,Matrix.of_apply,wire k c X he hm,← e.eq_symm_apply,
      sum_ite_eq',mem_univ,ite_true]
    by_cases hl : l = c <;> simp [put,reorder,hl]
  funext l
  by_cases hl : l = c <;> simp [before,put,reorder,hl]

theorem back (c : Col) (X : Tr) {A B : Mask} (he : C A = C B) {e : Perm}
    (hm : ∀ i j, Match A B i j ↔ e i = j) (Y : Row) :
    after k c B (put k c X (query k A 0)) Y = restore k e Y := by
  simp only [after,wire k c X he hm,sum_ite_eq,mem_univ,ite_true,success k c X he]
  rfl

theorem retained (c : Col) (X : Tr) {A B : Mask} (he : C A = C B) {e : Perm}
    (hm : ∀ i j, Match A B i j ↔ e i = j) (V : Map) :
    run k c B V (put k c X (query k A 0)) =
      restore k e (V (put k c (reorder k e X) 0)) := by
  rw [run,feed k c X he hm,back k c X he hm]

theorem blank (c : Col) (X : Tr) {A B : Mask} (he : C A ≠ C B) (V : Map) :
    run k c B V (put k c X (query k A 0)) = 0 := by
  have hn : ¬agrees k c B (put k c X (query k A 0)) := by
    rw [agrees,QueryMatch.read_put]
    exact he
  simp only [run,after,selects,hn,false_and,ite_false,sum_const_zero]
  rfl

end

/-! ## Charging every relabeled helper and the returned word -/

section

variable (k : ℕ)
local notation "Tr" => IntervalTriangle.Table k
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "r₀" => rounds k
local notation "Mask" => Fin (aux k) → ZMod (QueryCharacter.small k)
local notation "ArSum" => Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum
local notation "QWork" => QueryMatch.work.eval k

def cost (w₁ d₁ e m : ℕ) := d₁ * (w₁*(e+m+1) + adder w₁)
local notation "price" m:arg => cost (width (FreeSet.index k)) (aux k) (QueryMatch.work.eval k) m

theorem mix {m : ℕ} (f : I → Tr → R) (hf : ∀ i, Has W w (f i) m)
    (P : I → Tr → Prop) [∀ i X, Decidable (P i X)]
    (hp : ∀ i, Builds W {fun X ↦ decide (P i X)} QWork) :
    Has W w (fun X ↦ ∑ i, if P i X then f i X else 0) (price m) := by
  have he := ArSum (QueryMatch.radix k) _
    (fun i ↦ QuerySingle.filter_word (hf i) (hp i)) univ
  rw [card_univ,Fintype.card_fin] at he
  exact he

theorem pre (hr : 16 ≤ r₀) (c : Col) (B : Mask) :
    BatchSize W w (before k c B) (price 0) := by
  have hu := PublicRefresh.identity k
  constructor
  · intro j l
    by_cases hl : l = c
    · simp only [before,Matrix.of_apply,hl,ite_true]
      exact (constant _).budget (Nat.zero_le _)
    simp only [before,Matrix.of_apply,ite_eq_right hl]
    exact mix k _ (fun i ↦ hu.mask i l) (fun i ↦ selects k c B i j)
      (fun i ↦ QueryMatch.select k hr c B i j)
  intro l
  by_cases hl : l = c
  · simp only [before,hl,ite_true]
    exact (constant _).budget (Nat.zero_le _)
  simp only [before,ite_eq_right hl]
  exact (hu.body l).budget (Nat.zero_le _)

theorem post (hr : 16 ≤ r₀) (c : Col) (B : Mask) {V : Map} {m : ℕ} (hv : Cost k V m) :
    Cost k (fun X ↦ after k c B X (V X)) (price m + w*(QWork+m+1)) := by
  constructor
  · intro i
    exact (mix k _ hv.1 (selects k c B i)
      (fun j ↦ QueryMatch.select k hr c B i j)).budget (Nat.le_add_right _ _)
  exact (QuerySingle.filter_word hv.2 (QueryMatch.accept k hr c B)).budget (Nat.le_add_left _ _)

noncomputable def costPoly (P : Polynomial ℕ) : Polynomial ℕ :=
  let a := Tangent.Clique.Direct.Flip.Original.size
  let b := (Polynomial.X+1)^2
  a * (b*(QueryMatch.work+P+1) + b*(4*b+2))

noncomputable def stage (P : Polynomial ℕ) : Polynomial ℕ :=
  (Tangent.Clique.Direct.Flip.Original.size+1)*rowPolynomial*(Polynomial.X+1)^2*costPoly 0 + P

noncomputable def work (P : Polynomial ℕ) : Polynomial ℕ :=
  costPoly (stage P) + (Polynomial.X+1)^2 * (QueryMatch.work+stage P+1)

theorem budget (P : Polynomial ℕ) : price (P.eval k) ≤ (costPoly P).eval k := by
  have hd := IntervalTriangle.room k
  have hw : w ≤ (k+1)^2 := (IntervalTriangle.widths k).2.2
  simp only [costPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_ofNat,Tangent.Clique.Direct.Flip.Original.size_eq]
  unfold cost adder
  gcongr

theorem charge (P : Polynomial ℕ) :
    (d+1)*n*w*(price 0) + P.eval k ≤ (stage P).eval k := by
  have hd := IntervalTriangle.room k
  have hn : n ≤ rowPolynomial.eval k := by
    rw [rowPolynomial_eval]
    exact IntervalOrdinary.length k
  have hw : w ≤ (k+1)^2 := (IntervalTriangle.widths k).2.2
  have hx := budget k 0
  rw [Polynomial.eval_zero] at hx
  simp only [stage,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_one,Tangent.Clique.Direct.Flip.Original.size_eq]
  gcongr

theorem build (hr : 16 ≤ r₀) (c : Col) (B : Mask) {V : Map} (P : Polynomial ℕ)
    (hv : Cost k V (P.eval k)) : Cost k (run k c B V) ((work P).eval k) := by
  have hg := PublicRefresh.compose k (bundle (pre k hr c B)) hv
  have hu : Cost k (fun X ↦ V (before k c B X)) ((stage P).eval k) :=
    ⟨fun i ↦ (hg.1 i).budget (charge k P),hg.2.budget (charge k P)⟩
  have he : price ((stage P).eval k) + w*(QWork+(stage P).eval k+1) ≤ (work P).eval k := by
    have hw : w ≤ (k+1)^2 := (IntervalTriangle.widths k).2.2
    simp only [work,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_one]
    exact Nat.add_le_add (budget k (stage P)) (Nat.mul_le_mul_right _ hw)
  have hh := post k hr c B hu
  exact ⟨fun i ↦ (hh.1 i).budget he,hh.2.budget he⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.QueryRoute
