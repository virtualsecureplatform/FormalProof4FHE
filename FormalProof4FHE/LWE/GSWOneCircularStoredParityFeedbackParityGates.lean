import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackParityDensity

/-! # Circuit cost of the public tests for parity summaries -/

namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.ParitySpace.Cost
open Prediction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Builds Signals bank)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit renaming combine → gate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => Circuit.wires k
local notation "V" => View k
local notation "Index" => Option (Option (Fin (dimension k)))
local notation "Family" => View k → Map (dimension k)


open Eliminate.Compile (pool seed input work)

open IntervalCover.Circuit.Gates.Validation (every)
open Distinct.Gates (equality eqCost)
open scoped Classical

variable (p : Plan k) (f : Guess k) {P Q : Polynomial ℕ}
  (hf : ∀ i, Builds (Circuit.wires k) {fun v ↦ f v i} (P.eval k))
  (D : Finset (Secret k)) (hd : D.card ≤ Q.eval k)

noncomputable def testCost (P Q : Polynomial ℕ) :=
  let u := Gates.budget P 1
  let t := u+u+1
  Q * (size * (t+t+1+1)+1)

noncomputable def search (P Q : Polynomial ℕ) := Q * (testCost P Q + 1)

include hf

theorem sample (x : Secret k) (l : Fin N) :
    Builds S {fun v ↦ step k p f v x l} ((Gates.budget P 1).eval k) := by
  rw [Gates.eval,Polynomial.eval_one,one_mul]
  simpa only [Gates.run,Function.iterate_one,one_mul] using! Gates.output k p f hf x 1 l

include hd in
theorem test (z : Secret k) :
    Builds S {fun v ↦ decide (Pass (step k p f v) D z)} ((testCost P Q).eval k) := by
  let u := (Gates.budget P 1).eval k
  let F := fun x v ↦ change (step k p f v) z x
  have h (x : Secret k) (l) : Builds S {fun v ↦ F x v l} (u+u+1) := by
    simpa only [F,change,plus,mix,origin,Bool.xor_false] using!
      gate (sample k p f hf (plus z x) l) (sample k p f hf x l) (· ^^ ·)
  have he := every (fun x : D ↦ fun v ↦ F x.val v = F (origin N) v)
    (fun x ↦ equality k _ _ (h x.val) (h (origin N)))
  rw [Fintype.card_coe] at he
  have ht (v : V) : decide (Pass (step k p f v) D z) =
      decide (∀ x : D, F x.val v = F (origin N) v) := by
    apply decide_eq_decide.mpr
    exact ⟨fun h x ↦ h _ x.property,fun h x hx ↦ h ⟨x,hx⟩⟩
  simp only [ht,testCost,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,size_eq]
  exact he.budget (Nat.mul_le_mul_right _ hd)

include hd in
theorem select (i : Fin N) (l : Fin N) (xs : List (Secret k)) :
    Builds S {fun v ↦ pick (step k p f v) D i xs l}
      (xs.length * ((testCost P Q).eval k + 1)) := by
  induction xs with
  | nil =>
    simp only [pick,List.length_nil,zero_mul]
    exact .constant _ _
  | cons a xs ih =>
    rw [List.length_cons,Nat.succ_mul,← add_assoc]
    convert gate ih (test k p f hf D hd (plus (unit i) a)) (fun r c ↦ if c then a l else r) using 2
    funext v
    simp [pick,ite_apply]

include hd in
theorem direction_bit (i l : Fin N) :
    Builds S {fun v ↦ dir (step k p f v) D i l} ((search P Q).eval k) := by
  have h := select k p f hf D hd i l D.toList
  rw [Finset.length_toList] at h
  simp only [search,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one]
  exact h.budget (Nat.mul_le_mul_right _ hd)

include hd
variable (a : Secret k) (R : View k → Map (dimension k)) (d : Option (Option (Fin (dimension k))))

theorem bits (I : List (Fin N)) (l : Fin N) :
    Builds (pool k a R)
      {fun v ↦ offset (step k p f v) D I (R v (seed k a d)) l}
      (I.length * (0 + (search P Q).eval k + 1 + 1)) := by
  induction I with
  | nil =>
    simp only [offset,List.length_nil,zero_mul]
    exact .constant _ _
  | cons i I ih =>
    have hi : Builds (pool k a R) S 0 := .wires Set.subset_union_left
    have hu := hi.series (direction_bit k p f hf D hd i l)
    rw [zero_add] at hu
    have ht := gate ih (gate (input k a R d i) hu (· && ·)) (· ^^ ·)
    rw [List.length_cons,Nat.succ_mul,← add_assoc]
    convert ht using 2
    funext v
    have he (b : Bool) (x y : Secret k) :
        (if b then plus x y else y) l = (y l ^^ (b && x l)) := by
      cases b <;> simp [plus,mix,origin,Bool.xor_comm]
    exact he _ _ _

noncomputable def queryCost (P Q : Polynomial ℕ) :=
  0 + size * (0 + search P Q + 1 + 1) + 1 + 0 + 1

noncomputable def price (P Q : Polynomial ℕ) :=
  size * queryCost P Q + Gates.budget P 1 + 0

theorem error (anchor : Secret k) (l : Fin N) :
    Builds (pool k a R)
      {fun v ↦ err (model (step k p f v) D anchor) l (R v (seed k a d))}
      ((price P Q).eval k + 0 + 1) := by
  let u := fun v ↦ R v (seed k a d)
  let y := fun v ↦ plus (plus (u v) (tag (step k p f v) D (u v))) anchor
  have hy (i) : Builds (pool k a R) {fun v ↦ y v i} ((queryCost P Q).eval k) := by
    have h := gate (gate (input k a R d i) (bits k p f hf D hd a R d (indices N) i)
      (· ^^ ·)) (.constant _ (anchor i)) (· ^^ ·)
    simpa only [queryCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_zero,
      Polynomial.eval_one,size_eq,indices,List.length_finRange,y,plus,tag,u,mix,origin,
      Bool.xor_false] using! h
  have hi : Builds (pool k a R) (Gates.state k y) (N * (queryCost P Q).eval k) := by
    simpa only [Fintype.card_fin,zero_add] using!
      Builds.parallel (Builds.wires (show S ⊆ pool k a R from Set.subset_union_left))
        (bank (fun i v ↦ y v i) hy)
  have ho : Builds (Gates.state k (fun v ↦ step k p f v (y v)))
      {fun v ↦ step k p f v (y v) l} 0 :=
    .wires (Set.singleton_subset_iff.mpr (Or.inr ⟨l,rfl⟩))
  simp only [price,Polynomial.eval_add,Polynomial.eval_zero,Polynomial.eval_mul,
    size_eq,Gates.eval,Polynomial.eval_one,one_mul]
  exact gate ((hi.series (Gates.round k p f hf y)).series ho) (input k a R d l) (· ^^ ·)

noncomputable def budget (P Q : Polynomial ℕ) :=
  let t := price P Q
  size * (size * ((size+1+1) * size * ((t+0+1+(t+0+1)+1+(t+0+1)+1)+(0+0+1)+1+0+1)))

noncomputable def generator (anchor : Secret k) : Family :=
  fun v ↦ solve (model (step k p f v) D anchor)

theorem small (anchor : Secret k) : Sampler.Gates.Small k (generator k p f D anchor) (budget P Q) := by
  intro x l
  simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_zero,size_eq]
  exact Compile.project k x (fun v ↦ model (step k p f v) D anchor)
    (fun R d ↦ error k p f hf D hd x R d anchor) l

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.ParitySpace.Cost
