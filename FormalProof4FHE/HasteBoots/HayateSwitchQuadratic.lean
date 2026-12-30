module
public import FormalProof4FHE.HasteBoots.HayateSwitchPullback

@[expose] public section
/-! The two-word partial sumcheck in linear.rs. The previous sum determines the linear coefficient. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

variable {E J : Type} [Field E] [Fintype J] {d : ℕ}

abbrev Poly2 (E : Type) := E × E

def advance (v : E) (p : Poly2 E) (z : E) :=
  p.1 + z * ((v - p.1 - p.1 - p.2) + z * p.2)

def dot (w a : J → E) := ∑ j, w j * a j

def total (w a : Table J d E) := ∑ r, dot (fun j => w j r) (fun j => a j r)

def polynomial (w a : Table J (d+1) E) : Poly2 E :=
  (total (takeBit false w) (takeBit false a), total (slope w) (slope a))

theorem sum_bits {X : Type} [AddCommMonoid X] (f : Bits (d+1) → X) :
    ∑ x, f x = (∑ b, f (Fin.cons false b)) + ∑ b, f (Fin.cons true b) := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (d+1) => Bool) f,
    Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  rfl

theorem total_split (w a : Table J (d+1) E) :
    total w a = total (takeBit false w) (takeBit false a) +
      total (takeBit true w) (takeBit true a) := sum_bits _

theorem advance_eq (w a : Table J (d+1) E) (x : E) :
    advance (total w a) (polynomial w a) x = total (fold w x) (fold a x) := by
  rw [advance,polynomial,total_split]
  simp only [total,dot,fold,line,slope,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro j _
  ring

theorem endpoints (v : E) (p : Poly2 E) :
    advance v p 0 + advance v p 1 = v := by
  unfold advance
  ring

open Polynomial in
theorem quadratic_few (v w : E) (p r : Poly2 E) (wrong : v ≠ w) :
    Few 2 fun x => advance v p x = advance w r x := by
  let l := fun (u : E) (h : Poly2 E) => u - h.1 - h.1 - h.2
  let P := C (p.2-r.2) * X^2 + C (l v p - l w r) * X + C (p.1-r.1)
  have at_x (x : E) : P.eval x = advance v p x - advance w r x := by
    simp only [P,l,advance,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    ring
  have nonzero : P ≠ 0 := by
    intro h
    have agree (x) : advance v p x = advance w r x := sub_eq_zero.mp
      ((at_x x).symm.trans (by rw [h,eval_zero]))
    exact wrong (by rw [← endpoints v p,agree,agree,endpoints])
  intro s hs
  refine le_trans (card_le_degree_of_subset_roots (p := P) ?_) natDegree_quadratic_le
  intro x hx
  exact (mem_roots nonzero).mpr ((at_x x).trans (sub_eq_zero.mpr (hs x hx)))

theorem sumcheck_step {I : Type} [Fintype I] [Fintype E]
    {C : I → (J → E) →ₗ[E] E} {m t A : ℕ} {e : J → Bits m} {z : Tape m t E}
    {y : Table I (d+1) E} (cap : A ≤ Fintype.card I) (ok : Clean C A e z y)
    (r : Table (Fin t) (d+1) E) (w : Table J (d+1) E) (v : E) (p : Poly2 E) :
    Few (max (M I A) 2) (fun x =>
      Supports C A e z (fold y x) (fold r x) (fun a => total (fold w x) a = advance v p x) ∧
        ¬ Supports C A e z y r (fun a => total w a = v)) := by
  apply fold_pullback cap ok r
  intro a wrong
  exact (quadratic_few (total w a) v (polynomial w a) p wrong).mono le_rfl fun x eq =>
    (advance_eq w a x).trans eq


end
end FormalProof4FHE.HasteBoots.HayateSwitch
