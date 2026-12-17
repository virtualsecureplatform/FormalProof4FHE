import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackInterpolation

/-! # Circuit cost of solving the interpolated equation -/

namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Interpolation.Cost
open Prediction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Builds Signals combine bank)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => Circuit.wires k
local notation "V" => View k
local notation "Index" => Option (Option (Fin (dimension k)))
local notation "Family" => View k → Map (dimension k)


open Eliminate.Compile (pool seed input work)
variable (p : Plan k) (f : Guess k) {b : ℕ}
  (hf : ∀ i, Builds (Circuit.wires k) {fun v ↦ f v i} b) (a : Secret k)

def line (u n : ℕ) := u + n * (0+(u+u+1)+1+1)
def price (u n : ℕ) := line u n + line u n + 1 + u + 1

include hf

theorem sample (R : Family) (x : Secret k) (l : Fin N) :
    Builds (pool k a R) {fun v ↦ step k p f v x l} (Gates.unitCost k b) := by
  have hi : Builds (pool k a R) S 0 := .wires Set.subset_union_left
  simpa only [Gates.run,Function.iterate_one,one_mul,zero_add] using!
    hi.series (Gates.output k p f hf x 1 l)

theorem interpolate (R : Family) (x : Guess k)
    (hx : ∀ i, Builds (pool k a R) {fun v ↦ x v i} 0) (l : Fin N) (I : List (Fin N)) :
    Builds (pool k a R) {fun v ↦ fit (step k p f v) I (x v) l}
      (line (Gates.unitCost k b) I.length) := by
  induction I with
  | nil =>
    simp only [fit,line,List.length_nil,zero_mul,add_zero]
    exact sample k p f hf a R _ l
  | cons i I ih =>
    have h := combine (sample k p f hf a R (origin N) l)
      (sample k p f hf a R (unit i) l) (· ^^ ·)
    have hr := combine ih (combine (hx i) h (· && ·)) (· ^^ ·)
    simpa only [fit,line,List.length_cons,Nat.succ_mul,add_assoc] using! hr

theorem error (anchor : Secret k) (R : Family) (d : Index) (l : Fin N) :
    Builds (pool k a R) {fun v ↦ err (model (step k p f v) anchor) l (R v (seed k a d))}
      (price (Gates.unitCost k b) N + 0 + 1) := by
  have hx := interpolate k p f hf a R (fun v ↦ R v (seed k a d)) (input k a R d) l (indices N)
  have hy := interpolate k p f hf a R (fun _ ↦ anchor) (fun i ↦ .constant _ _) l (indices N)
  have hz := combine (combine hx hy (· ^^ ·)) (sample k p f hf a R anchor l) (· ^^ ·)
  simpa only [indices,List.length_finRange] using! combine hz (input k a R d l) (· ^^ ·)

noncomputable def budget (P : Polynomial ℕ) :=
  let u := Gates.budget P 1
  let l := u + size * (0+(u+u+1)+1+1)
  let t := l + l + 1 + u + 1
  size * (size * ((size+1+1) * size * ((t+0+1+(t+0+1)+1+(t+0+1)+1)+(0+0+1)+1+0+1)))

omit hf in
theorem eval (P : Polynomial ℕ) :
    (budget P).eval k = N * (N * work k (price (Gates.unitCost k (P.eval k)) N)) := by
  simp only [budget,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
    Polynomial.eval_zero,Gates.eval,size_eq,one_mul]
  rfl

def generator (anchor : Secret k) : Family := fun v ↦ solve (model (step k p f v) anchor)

omit hf in
theorem small {P : Polynomial ℕ} (h : ∀ i, Builds S {fun v ↦ f v i} (P.eval k))
    (anchor : Secret k) : Sampler.Gates.Small k (generator k p f anchor) (budget P) := by
  intro x l
  rw [eval]
  exact Compile.project k x (fun v ↦ model (step k p f v) anchor) (error k p f h x anchor) l

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Interpolation.Cost
