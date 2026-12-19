module
public import FormalProof4FHE.TFHE.PBSBranchStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Branch
open Double Triple.Dormant Fiber Slide

set_option exponentiation.threshold 8192
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

open Route (seek wireCost pullAt)

/-- The first instruction may use any two inputs. Later instructions
can start a new branch or use the latest result on either side. -/
def start (n : ℕ) : List Op → Prop
  | [] => True
  | o::os => start n os ∧ (firstRead n os o ∨ readsLast o)

theorem of_linked (n : ℕ) (os : List Op) (h : linked os) : start n os := by
  induction os with
  | nil => exact trivial
  | cons o os ih =>
    refine ⟨ih h.2,h.1.imp_left ?_⟩
    rintro rfl
    exact ⟨Fin.ofNat (n+1) o.1,trivial,.inl rfl⟩

theorem seek_le (os : List Op) (o : Op) (h : start n (o::os)) :
    seek n (os.length+1) os o ≤ os.length + 1 := by
  induction os generalizing o with
  | nil =>
    have hh : firstRead n [] o := ⟨Fin.ofNat (n+1) o.1,trivial,.inl rfl⟩
    simp [seek,hh]
  | cons p os ih =>
    rw [seek]
    by_cases hr : firstRead n (p::os) o
    · rw [ite_eq_left hr]
      omega
    rw [ite_eq_right hr]
    apply Nat.add_le_add_right
    rcases h.2.resolve_left hr with h₀|h₀
    · refine (min_le_left _ _).trans ?_
      simp only [h₀,Slide.ready,↓reduceIte]
      exact ih p h.1
    refine (min_le_right _ _).trans ?_
    simp only [h₀,Slide.ready,↓reduceIte]
    exact ih p h.1

theorem wire_le (os : List Op) (i : ℕ) (h : start n os) :
    wireCost n os i ≤ os.length := by
  induction os generalizing i with
  | nil => exact le_rfl
  | cons p os ih =>
    cases i with
    | zero => exact seek_le _ _ h
    | succ i => exact (ih i h.1).trans (Nat.le_succ _)

theorem ordered_start (os : List Op) (o : Op) (h : start n (o::os)) :
    start n (ordered o::os) := by
  rw [ordered]
  split
  · refine ⟨h.1,?_⟩
    rcases h.2 with ⟨a,ha,hx⟩|hl
    · exact .inl ⟨a,ha,hx.symm⟩
    exact .inr (Or.symm hl)
  exact h

theorem fits_start (os : List Op) (o : Op) (h : start n (o::os)) (hn : os.length ≤ 2501) :
    fits n os (ordered o) := by
  have hl := wire_le os (ordered o).1 h.1
  have hr := wire_le os (ordered o).2 h.1
  have hh := seek_le os _ (ordered_start os o h)
  refine ⟨hn,?_,by omega,by omega⟩
  rw [Route.headCost]
  split <;> omega

theorem starts (os : List Op) (h : start n os) (hn : os.length ≤ 2502) : accepts n os := by
  induction os with
  | nil => exact trivial
  | cons o os ih =>
    rw [List.length_cons] at hn
    exact ⟨ih h.1 (by omega),(covered os o (fits_start os o h (by omega))).trans (by decide)⟩

end Circuit.Branch
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
