module
public import FormalProof4FHE.HasteBoots.WhirInputAudit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPlanBudget
open WhirStageReader (Spec planAt)
open NativeRootMessage (Digest)

/-- Check the public dimensions without multiplying untrusted lengths.
The two divisions are guarded and both subtractions are bounded. -/
def check (rows queries extra t : ℕ) : Bool :=
  if rows = 0 then true
  else if queries = 0 then false
  else
    let limit := 2^48 / rows
    if t > limit then false
    else
      let width := (limit - t + 1) / queries
      decide (4 ≤ width ∧ extra ≤ width - 4)

theorem exact_check (rows queries extra t degree : ℕ)
    (shape : queries * (4 + extra) = degree + 1) :
    check rows queries extra t = true ↔ rows * (degree + t) ≤ 2^48 := by
  have pos : 0 < queries := Nat.pos_of_ne_zero (by
    intro eq
    rw [eq,zero_mul] at shape
    omega)
  by_cases empty : rows = 0
  · simp [check,empty]
  have rp := Nat.pos_of_ne_zero empty
  rw [Nat.mul_comm rows,← Nat.le_div_iff_mul_le rp]
  simp only [check,empty,ne_of_gt pos,↓reduceIte]
  split
  · simp only [Bool.false_eq_true,false_iff]; omega
  · rw [decide_eq_true_eq]
    have eq : 4 + extra ≤ (2^48 / rows - t + 1) / queries ↔
        (4 + extra) * queries ≤ 2^48 / rows - t + 1 := Nat.le_div_iff_mul_le pos
    rw [Nat.mul_comm (4 + extra),shape] at eq
    omega

variable {p r : ℕ} (s : Spec p r)

def queries := (s.shape.queries (finCongr s.book.count s.j)).val

def stage := check r (queries s) p (s.shape.stages.val - 1)

theorem stage_iff (pr : Digest) :
    stage s = true ↔ (planAt s pr).Fits := by
  have count := s.book.count
  unfold stage
  rw [show s.shape.stages.val - 1 = s.t by omega]
  exact exact_check r (queries s) p s.t _ (s.book.parts s.j).width

variable {pl pk rl rr : ℕ} (l : Spec pl rl) (z : Spec pk rr)

def preflight (q n : ℕ) :=
  decide (q ≤ 2^46 ∧ n ≤ 2^48) && stage l && stage z

theorem preflight_iff (pr : Digest) (q n : ℕ) :
    preflight l z q n = true ↔
      q ≤ 2^46 ∧ n ≤ 2^48 ∧ (planAt l pr).Fits ∧ (planAt z pr).Fits := by
  simp only [preflight,Bool.and_eq_true,decide_eq_true_eq,stage_iff _ pr,and_assoc]

end FormalProof4FHE.HasteBoots.WhirPlanBudget
