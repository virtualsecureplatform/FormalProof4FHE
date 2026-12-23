import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackEliminate

/-! # Shared Boolean circuit for the fixed-point projection -/

namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Compile
open Prediction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Builds Signals combine bank)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => Circuit.wires k
local notation "V" => View k
local notation "Index" => Option (Option (Fin (dimension k)))
local notation "Family" => View k → Map (dimension k)

def seed (a : Secret k) : Index → Secret k
  | none => a
  | some none => origin N
  | some (some j) => unit j

def pool (a : Secret k) (R : Family) : Signals V :=
  S ∪ Set.range fun d : Index × Fin N ↦ fun v ↦ R v (seed k a d.1) d.2

def work (b : ℕ) :=
  (N+1+1) * N * ((b + 0 + 1 + (b + 0 + 1) + 1 +
    (b + 0 + 1) + 1) + (0+0+1) + 1 + 0 + 1)

def cost (b : ℕ) := work k (Gates.unitCost k b)

variable (p : Plan k) (f : Guess k) {b : ℕ}
  (hf : ∀ i, Builds (Circuit.wires k) {fun v ↦ f v i} b) (a : Secret k)

theorem input (R : Family) (d : Index) (l : Fin N) :
    Builds (pool k a R) {fun v ↦ R v (seed k a d) l} 0 :=
  .wires (Set.singleton_subset_iff.mpr (Or.inr ⟨(d,l),rfl⟩))

include hf

theorem read_error (R : Family) (d : Index) (i : Fin N) :
    Builds (pool k a R) {fun v ↦ err (step k p f v) i (R v (seed k a d))}
      (Gates.unitCost k b + 0 + 1) := by
  let u : Guess k := fun v ↦ R v (seed k a d)
  have hi : Builds (pool k a R) (Gates.state k u) 0 := by
    apply Builds.wires
    rintro _ (h | ⟨l,rfl⟩)
    · exact Or.inl h
    exact Or.inr ⟨(d,l),rfl⟩
  have ho : Builds (Gates.state k (fun v ↦ step k p f v (u v)))
      {fun v ↦ step k p f v (u v) i} 0 :=
    .wires (Set.singleton_subset_iff.mpr (Or.inr ⟨i,rfl⟩))
  have ht : Builds (pool k a R) {fun v ↦ step k p f v (u v) i} (Gates.unitCost k b) := by
    simpa only [zero_add,add_zero] using! hi.series ((Gates.round k p f hf u).series ho)
  exact combine ht (input k a R d i) (· ^^ ·)

omit hf
variable (g : View k → Map (dimension k)) {u : ℕ}
  (hg : ∀ (R : View k → Map (dimension k)) (d : Option (Option (Fin (dimension k)))) (i : Fin (dimension k)),
    Builds (pool k a R) {fun v ↦ err (g v) i (R v (seed k a d))} (u + 0 + 1))
include hg

theorem update_pool (R : Family) (i j : Fin N) :
    Builds (pool k a R) (pool k a (fun v ↦ nextMap (g v) (R v) i j)) (work k u) := by
  let d₀ : Index := some none
  let d₁ : Index := some (some j)
  have h (d : Index × Fin N) : Builds (pool k a R)
      {fun v ↦ nextMap (g v) (R v) i j (seed k a d.1) d.2}
      ((u + 0 + 1 + (u + 0 + 1) + 1 +
        (u + 0 + 1) + 1) + (0+0+1) + 1 + 0 + 1) := by
    have hp := combine (hg R d₀ i) (hg R d₁ i) (· ^^ ·)
    have hc := combine hp (hg R d.1 i) (· && ·)
    have hv := combine (input k a R d₀ d.2) (input k a R d₁ d.2) (· ^^ ·)
    have ht := combine (combine hc hv (· && ·)) (input k a R d.1 d.2) (· ^^ ·)
    convert ht using 2
    funext v
    have aux (c : Bool) (x y z : Bits N) :
        (if c then mix x y z else x) d.2 =
          ((c && (y d.2 ^^ z d.2)) ^^ x d.2) := by
      cases c <;> simp [mix,Bool.xor_left_comm,Bool.xor_comm]
    exact aux _ _ _ _
  have hs := Builds.parallel (Builds.wires (show S ⊆ pool k a R from Set.subset_union_left))
    (bank _ h)
  simpa only [zero_add,Fintype.card_prod,Fintype.card_option,Fintype.card_fin] using! hs

theorem sweep_pool (R : Family) (i : Fin N) (J : List (Fin N)) :
    Builds (pool k a R) (pool k a (fun v ↦ sweep (g v) (R v) i J))
      (J.length * work k u) := by
  induction J with
  | nil => simp only [List.length_nil,zero_mul]; exact .wires Set.Subset.rfl
  | cons j J ih =>
    rw [List.length_cons,Nat.succ_mul]
    exact ih.series (update_pool k a g hg _ i j)

theorem all_rows (I : List (Fin N)) :
    Builds S (pool k a (fun v ↦ reduce (g v) I)) (I.length * (N * work k u)) := by
  induction I with
  | nil =>
    have hi := bank (fun d : Index × Fin N ↦ fun _ : V ↦ seed k a d.1 d.2)
      (fun _ ↦ Builds.constant S _)
    simpa only [List.length_nil,zero_mul,mul_zero,zero_add] using!
      Builds.parallel (Builds.wires (show S ⊆ S from Set.Subset.rfl)) hi
  | cons i I ih =>
    rw [List.length_cons,Nat.succ_mul]
    have he := sweep_pool k a g hg (fun v ↦ reduce (g v) I) i (indices N)
    rw [indices,List.length_finRange] at he
    exact ih.series he

theorem project (l : Fin N) :
    Builds S {fun v ↦ solve (g v) a l} (N * (N * work k u)) := by
  have h := all_rows k a g hg (indices N)
  rw [indices,List.length_finRange] at h
  simpa only [add_zero] using!
    h.series (input k a (fun v ↦ solve (g v)) none l)

omit hg
include hf

noncomputable def budget (P : Polynomial ℕ) :=
  let u := Gates.budget P 1
  size * (size * ((size+1+1) * size * ((u+0+1+(u+0+1)+1+(u+0+1)+1)+(0+0+1)+1+0+1)))

omit hf in
theorem eval (P : Polynomial ℕ) :
    (budget P).eval k = N * (N * cost k (P.eval k)) := by
  simp only [budget,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
    Polynomial.eval_zero,Gates.eval,size_eq,one_mul]
  rfl

def guess : Guess k := fun v ↦ solve (step k p f v) a

theorem output (l : Fin N) :
    Builds S {fun v ↦ guess k p f a v l} (N * (N * cost k b)) := by
  exact project k a (step k p f) (read_error k p f hf a) l

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Compile
