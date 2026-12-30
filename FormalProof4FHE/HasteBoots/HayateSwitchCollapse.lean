module
public import FormalProof4FHE.HasteBoots.HayateSwitchQuadratic

@[expose] public section
/-! Row-major folding and the equality-polynomial vector used to combine the initial claims. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

variable {E I J : Type} [Field E] {d : ℕ}

def collapse : ∀ {d}, (Fin d → E) → Table J d E → J → E
  | 0, _, a => fun j => a j default
  | _+1, γ, a => collapse (Fin.tail γ) (fold a (γ 0))

def low (x : E) (b : Bool) := if b then x else 1-x

def eqWeight (γ : Fin d → E) (r : Bits d) := ∏ l, low (γ l) (r l)

def combine (γ : Fin d → E) (v : Bits d → E) := ∑ r, eqWeight γ r * v r

def mixRows (v : Bits (d+1) → E) (x : E) : Bits d → E :=
  fun r => v (Fin.cons false r) + x * (v (Fin.cons true r) - v (Fin.cons false r))

theorem eqWeight_cons (γ : Fin (d+1) → E) (b : Bool) (r : Bits d) :
    eqWeight γ (Fin.cons b r) = low (γ 0) b * eqWeight (Fin.tail γ) r := by
  rw [eqWeight,Fin.prod_univ_succ]
  simp [eqWeight,Fin.tail]

theorem combine_zero (γ : Fin 0 → E) (v : Bits 0 → E) : combine γ v = v default := by
  rw [combine,sum_eq_single_of_mem default (mem_univ _)]
  · simp [eqWeight]
  · exact fun r _ h => (h (Subsingleton.elim _ _)).elim

theorem combine_succ (γ : Fin (d+1) → E) (v : Bits (d+1) → E) :
    combine γ v = combine (Fin.tail γ) (mixRows v (γ 0)) := by
  rw [combine,sum_bits,← sum_add_distrib,combine]
  refine sum_congr rfl fun r _ => ?_
  rw [eqWeight_cons,eqWeight_cons]
  simp only [low,mixRows,Bool.false_eq_true,↓reduceIte]
  ring

theorem collapse_eq (γ : Fin d → E) (a : Table J d E) (j : J) :
    collapse γ a j = combine γ (a j) := by
  induction d with
  | zero => exact (combine_zero _ _).symm
  | succ d ih => rw [collapse,ih,combine_succ γ]; rfl

theorem collapse_bundle (C : I → (J → E) →ₗ[E] E) (γ : Fin d → E) (a : Table J d E)
    (i : I) : C i (collapse γ a) = collapse γ (fun i => bundle C i a) i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [collapse,collapse,ih]
    exact congrArg (fun v => collapse (Fin.tail γ) v i) (funext (bundle_fold C a · (γ 0)))

variable [Fintype J]

def targets (w : J → E) (a : Table J d E) : Bits d → E :=
  fun r => dot w (fun j => a j r)

theorem targets_fold (w : J → E) (a : Table J (d+1) E) (x : E) :
    targets w (fold a x) = mixRows (targets w a) x := by
  funext r
  simp only [targets,dot,fold,line,slope,takeBit,mixRows,Pi.add_apply,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul,mul_add,mul_sub,mul_sum,sum_add_distrib,sum_sub_distrib]
  simp only [mul_left_comm (w _) x]

theorem targets_eq (w : J → E) (γ : Fin d → E) (a : Table J d E) :
    dot w (collapse γ a) = combine γ (targets w a) := by
  induction d with
  | zero => exact (combine_zero γ (targets w a)).symm
  | succ d ih => rw [collapse,ih,targets_fold,combine_succ γ]

theorem total_zero (w a : Table J 0 E) :
    total w a = dot (fun j => w j default) (fun j => a j default) := by
  rw [total,sum_eq_single_of_mem default (mem_univ _)]
  · exact fun r _ h => (h (Subsingleton.elim _ _)).elim


end
end FormalProof4FHE.HasteBoots.HayateSwitch
