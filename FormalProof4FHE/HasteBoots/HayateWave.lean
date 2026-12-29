module
public import VCVio.Quantum.Oracle.Compressed.ProjectorEvent

@[expose] public section
/-!
# Projected masses of pure states

Use the Euclidean norm on finite registers. All comparisons below
allow subnormalised states and contractions. A predicate on the
computational basis gives a diagonal orthogonal projection.
-/
namespace FormalProof4FHE.HasteBoots.HayateWave

open Matrix Finset
open scoped Matrix.Norms.L2Operator Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

abbrev Wave (I : Type) := I → ℂ

variable {I J : Type} [Fintype I] [Fintype J]

def mass (v : Wave I) := ∑ i, ‖v i‖^2

def amp (v : Wave I) := √(mass v)

theorem nonneg (v : Wave I) : 0 ≤ mass v := sum_nonneg (fun _ _ => sq_nonneg _)
theorem pos (v : Wave I) : 0 ≤ amp v := Real.sqrt_nonneg _
theorem square (v : Wave I) : amp v ^ 2 = mass v := Real.sq_sqrt (nonneg _)

@[simp] theorem zero : amp (0 : Wave I) = 0 := by simp [amp,mass]

theorem triangle (u v : Wave I) : amp (u + v) ≤ amp u + amp v :=
  Matrix.sqrt_sum_norm_add_sq_le u v

theorem minus (u v : Wave I) : amp (u-v) ≤ amp u + amp v := by
  have h : amp (-v) = amp v := by simp [amp,mass]
  rw [sub_eq_add_neg]
  exact (triangle u (-v)).trans_eq (by rw [h])

theorem op [DecidableEq I] (U : Matrix J I ℂ) (v : Wave I) :
    amp (U *ᵥ v) ≤ ‖U‖ * amp v := Matrix.sqrt_sum_norm_mulVec_sq_le _ _

theorem shrink [DecidableEq I] {U : Matrix J I ℂ} (h : ‖U‖ ≤ 1) (v : Wave I) :
    amp (U *ᵥ v) ≤ amp v :=
  (op U v).trans (mul_le_of_le_one_left (pos _) h)

def cut (p : I → Prop) (v : Wave I) : Wave I := fun i => if p i then v i else 0

omit [Fintype I] in
theorem sub (p : I → Prop) (u v : Wave I) :
    cut p (u-v) = cut p u - cut p v := by
  funext i
  simp only [cut,Pi.sub_apply]
  split <;> simp

omit [Fintype I] in
theorem and (p q : I → Prop) (v : Wave I) :
    cut (fun i => p i ∧ q i) v = cut p (cut q v) := by
  funext i
  by_cases h : p i <;> simp [cut,h]

theorem weight (p : I → Prop) (v : Wave I) :
    mass (cut p v) = ∑ i, if p i then ‖v i‖^2 else 0 := by
  exact sum_congr rfl fun i _ => by by_cases h : p i <;> simp [cut,h]

theorem lighter (p : I → Prop) (v : Wave I) : mass (cut p v) ≤ mass v := by
  rw [weight]
  exact sum_le_sum fun i _ => by split <;> [exact le_rfl; exact sq_nonneg _]

theorem projection (p : I → Prop) (v : Wave I) : amp (cut p v) ≤ amp v :=
  Real.sqrt_le_sqrt (lighter _ _)

theorem mono {p q : I → Prop} (h : ∀ i, p i → q i) (v : Wave I) :
    mass (cut p v) ≤ mass (cut q v) := by
  rw [weight,weight]
  refine sum_le_sum fun i _ => ?_
  by_cases hy : p i
  · simp [hy,h _ hy]
  simp [hy]
  split <;> positivity

theorem split (p q : I → Prop) (v : Wave I) :
    mass (cut (fun i => p i ∨ q i) v) ≤ mass (cut p v) + mass (cut q v) := by
  rw [weight,weight,weight,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hl : p i <;> by_cases hr : q i <;> simp [hl,hr]

theorem union (p : J → I → Prop) (v : Wave I) :
    mass (cut (fun i => ∃ j, p j i) v) ≤ ∑ j, mass (cut (p j) v) := by
  simp_rw [weight]
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_le_sum fun i _ => ?_
  split
  · next h =>
      obtain ⟨j,hj⟩ := h
      refine le_trans ?_ (single_le_sum (fun k _ => ?_) (mem_univ j))
      · simp [hj]
      split <;> positivity
  exact sum_nonneg fun j _ => by split <;> positivity

theorem choose (s : I → J) (v : Wave I) :
    ∑ x, mass (cut (fun i => s i = x) v) = mass v := by
  simp_rw [weight]
  rw [sum_comm]
  simp [mass]

theorem commute [DecidableEq I] (p : I → Prop) (U P : Matrix I I ℂ)
    (acts : ∀ v, P *ᵥ v = cut p v) (small : ‖U‖ ≤ 1)
    {δ : ℝ} (err : ‖P * U - U * P‖ ≤ δ) (v : Wave I) :
    amp (cut p (U *ᵥ v)) ≤ amp (cut p v) + δ * amp v := by
  have eq : cut p (U *ᵥ v) = U *ᵥ cut p v + (P * U - U * P) *ᵥ v := by
    rw [← acts,← acts,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec]
    abel
  rw [eq]
  exact (triangle _ _).trans (add_le_add (shrink small _)
    ((op _ _).trans (mul_le_mul_of_nonneg_right err (pos _))))

end
end FormalProof4FHE.HasteBoots.HayateWave
