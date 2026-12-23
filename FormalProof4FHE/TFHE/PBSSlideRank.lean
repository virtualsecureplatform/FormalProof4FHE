module
public import FormalProof4FHE.TFHE.PBSSlideFirst
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slide
open Double Triple.Dormant Fiber

/-- An instruction can start a branch, consume an earlier result for
the first time, or do both. Inputs are identified modulo their count. -/
def step (n : ℕ) (os : List Op) (o : Op) := frontier os o ∨ firstRead n os o

instance stepDec (n : ℕ) (os : List Op) (o : Op) : Decidable (step n os o) := by
  rw [step]
  infer_instance

def check (n : ℕ) : List Op → Prop
  | [] => True
  | o::os => check n os ∧ step n os o

instance checks (n : ℕ) (os : List Op) : Decidable (check n os) := by
  induction os with
  | nil => exact isTrue trivial
  | cons o os ih =>
    rw [check]
    exact instDecidableAnd

theorem linked_check (n : ℕ) (os : List Op) (h : Fiber.linked os) : check n os := by
  induction os with
  | nil => exact trivial
  | cons o os ih =>
    rw [Fiber.linked] at h
    refine ⟨ih h.2,?_⟩
    rcases h.1 with rfl|hx
    · exact .inr ⟨Fin.ofNat (n+1) o.1,trivial,.inl rfl⟩
    cases os with
    | nil => exact .inr ⟨Fin.ofNat (n+1) o.1,trivial,.inl rfl⟩
    | cons p os =>
      rcases hx with hx|hx
      · exact .inl (.inl (by rw [hx];exact trivial))
      exact .inl (.inr (by rw [hx];exact trivial))

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem step_bound (os : List Op) (o : Op) (h : step n os o) (hn : os.length ≤ 846) :
    (stockLaw rows (n+1)).real (Set.ofPred (loss bits t os o)) ≤ 1/2^50 := by
  rcases h with h|h
  · exact frontier_bound bits rows t os o h hn
  exact (first_bound bits rows t os o h hn).trans (by norm_num)

theorem failed_step (os : List Op) (o : Op) (v : Batch (n+1))
    (h : broke bits t (o::os) v) : broke bits t os v ∨ loss bits t os o v :=
  or_iff_not_imp_left.mpr fun hn => ⟨hn,h⟩

theorem rank_bound (os : List Op) (h : check n os) (hn : os.length ≤ 847) :
    (stockLaw rows (n+1)).real (Set.ofPred (broke bits t os)) ≤ os.length * (1/2^50) := by
  induction os with
  | nil => exact Fiber.rank_bound bits rows t _ trivial hn
  | cons o os ih =>
    rw [List.length_cons] at hn
    refine (measureReal_mono (fun v hv => failed_step bits t os o v hv)).trans
      ((measureReal_union_le _ _).trans ((add_le_add (ih h.1 (by omega))
        (step_bound bits rows t os o h.2 (by omega))).trans ?_))
    simp only [List.length_cons,Nat.cast_succ,add_mul,one_mul,le_refl]

end Circuit.Slide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
