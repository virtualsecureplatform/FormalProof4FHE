module
public import FormalProof4FHE.TFHE.PBSPhaseSumPair
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.PhaseSum
open Double Triple.Dormant
open scoped Classical
variable {X S Y B A : Type} [Fintype X] [Fintype S] [Fintype B] [Fintype A] [AddCommGroup A]

variable (sample : S → X → Y) (state : Y → S) (label : Y → B)
variable (w : Y → A) (L : List (Y → A)) (F : S → A → ℝ)
variable (v : B → A) (r : ℕ) (z : A)

def step (s : S) (z : A) :=
  𝔼 x, F (state (sample s x)) (z + w (sample s x))

def walk : List (Y → A) → (S → A → ℝ) → S → A → ℝ
  | [], G => G
  | a::L, G => step sample state a (walk L G)

omit [Fintype S] [Fintype A] in
theorem append (M : List (Y → A)) :
    walk sample state (L ++ M) F = walk sample state L (walk sample state M F) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.cons_append,walk,ih]

def displacement (t : Fin r → B) := ∑ i, v (t i)

def power (H : A → ℝ) (z : A) :=
  ∑ t : Fin r → B, (H (z + displacement v r t))^2

omit [Fintype A] in
theorem start (H : A → ℝ) : power v 0 H z = H z ^ 2 := by
  simp [power,displacement]

omit [Fintype A] in
theorem expand (H : A → ℝ) :
    power v (r+1) H z =
      ∑ t : Fin r → B, ∑ b, H (z + displacement v r t + v b)^2 := by
  let e := Fin.consEquiv (fun _ : Fin (r+1) => B)
  rw [power,← Fintype.sum_equiv e (fun t => H (z+displacement v (r+1) (e t))^2)
    _ (fun _ => rfl),Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => ?_
  have he : e (b,t) = Fin.cons b t := rfl
  rw [he,displacement,Fin.sum_univ_succ]
  simp only [Fin.cons_succ,Fin.cons_zero,displacement,add_left_comm,add_comm]
end Circuit.PhaseSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
