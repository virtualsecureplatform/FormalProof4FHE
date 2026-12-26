module
public import FormalProof4FHE.TFHE.PBSScreenStep
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Screen
open Triple.Dormant
variable (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op)
local notation "F" => fun b => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d b))

local notation "B" => Offset.baseline t d bits rows
local notation "C" => Offset.correction t d bits rows

def count (n : ℕ) : List Op → ℕ
  | [] => 0
  | a::b => if paid n b a then count n b else count n b + 1

def residual : List Op → ℝ
  | [] => 0
  | a::b => if paid n b a then residual b else residual b + term t d bits rows b a

theorem known (hd : 42 ≤ d) (hu : d ≤ 76) (hc : count n os = 0) :
    (F) os ≤ os.length * (1/2^40) := by
  induction os with
  | nil =>
    have he : Set.ofPred (Tilt.failure bits t d []) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => by
        obtain ⟨_,hi,_⟩ := h
        simp at hi
    simp [he]
  | cons a b ih =>
    rw [count] at hc
    split at hc
    next hp =>
      refine (charge t d bits rows b a hd hu hp).trans ?_
      rw [List.length_cons,Nat.cast_succ,add_mul,one_mul]
      exact add_le_add (ih hc) le_rfl
    omega

theorem removed (hd : 42 ≤ d) (hu : d ≤ 76) :
    C os + count n os * (1/2^40) ≤ residual t d bits rows os + os.length * (1/2^40) := by
  induction os with
  | nil => simp [Offset.correction,Endpoint.prefixes,Logged.normalized,count,residual]
  | cons a b ih =>
    rw [correction_step,count,residual,List.length_cons,Nat.cast_succ]
    by_cases hp : paid n b a
    · simp only [hp,↓reduceIte]
      linarith only [ih,term_paid t d bits rows b a hd hu hp]
    rw [ite_eq_right hp,ite_eq_right hp,Nat.cast_succ]
    linarith only [ih]

/-- A sufficient test involving just the unpaid gates. The global
comparison loss is used once. -/
theorem sufficient {p q : ℕ} (H : Hybrid.Budget d p q) (hu : d ≤ 76)
    (h : 0 < count n os → residual t d bits rows os ≤
      count n os * (1/2^40) - os.length * (1/2^p)) :
    (F) os ≤ os.length * (1/2^40) := by
  by_cases hc : count n os = 0
  · exact known t d bits rows os H.low hu hc
  refine (interval t d bits rows os H).2.trans ?_
  linarith only [removed t d bits rows os H.low hu,h (Nat.pos_of_ne_zero hc)]
end Circuit.Screen
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
