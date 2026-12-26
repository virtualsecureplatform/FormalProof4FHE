module
public import FormalProof4FHE.TFHE.PBSRotorApply
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rotor
open Double Triple.Dormant Transcript
open scoped Classical
open ShuffleSum (preimage disp fibres)
open Letters (Alphabet)

variable {r : ℕ} (W : Fin r → C)

open Letters (places)
variable {n t : ℕ} (q : Harmonic.Tuple n) (a b : C)

theorem order (r t : ℕ) : List.ofFn (input (stripe r t b) a) =
    List.replicate t (point (a*b)) ++ List.replicate r (point a) := by
  induction t with
  | zero =>
    have hh : input (stripe r 0 b) a = fun _ => point a := by
      funext i
      simp [input,stripe]
    rw [hh,List.ofFn_const,List.replicate_zero,List.nil_append,Nat.add_zero]
  | succ j ih =>
    have hh : input (stripe r (j+1) b) a =
        Fin.cons (point (a*b)) (input (stripe r j b) a) := by
      funext i
      cases i using Fin.cases <;> simp [input,stripe]
    rw [hh,List.ofFn_succ,List.replicate_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,ih,List.cons_append]

theorem distinct (ha : odd a) (hb : 2 ≤ b.val) : point (a*b) ≠ point a := by
  intro h
  have he := inject h
  obtain ⟨u,hu⟩ := undo a ha
  have hx : b = 1 := by
    calc
      b = (a*u)*b := by rw [hu,one_mul]
      _ = a*u := by rw [mul_right_comm,he]
      _ = 1 := hu
  subst b
  exact absurd hb (by decide)

theorem enough (ha : odd a) (hb : 2 ≤ b.val)
    (h : 2*r + 1 ≤ (places q (point a)).card)
    (k : 2*t + 1 ≤ (places q (point (a*b))).card) :
    ShuffleSum.enough q (input (stripe r t b) a) := by
  have he := distinct a b ha hb
  rw [ShuffleSum.enough,order]
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · obtain rfl := (List.mem_replicate.mp hx).2
    simpa [List.count_append,List.count_replicate,he,Ne.symm he] using k
  obtain rfl := (List.mem_replicate.mp hx).2
  simpa [List.count_append,List.count_replicate,he,Ne.symm he] using h
end Circuit.Rotor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
