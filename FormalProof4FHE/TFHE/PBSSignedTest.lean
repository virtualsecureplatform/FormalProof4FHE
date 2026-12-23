module
public import FormalProof4FHE.TFHE.PBSSignedRank
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Signed
open Double Triple.Dormant Fiber

set_option exponentiation.threshold 8192

variable (s : Setup stock) (t : Twiddles) (w : Sample) (f : ℕ → Cipher)

theorem current (os : List Op) (p : Op) (h : mobile s t f os p w) :
    Stride.Shiftable (record (withRing s w.1) t w.2.2 (tree f os p.1) (tree f os p.2) w.2.1) := by
  rw [record,query_eq]
  obtain ⟨d,hd,he⟩ := h
  refine ⟨d,fun c hc => hd c ?_,he⟩
  exact (List.mem_append.mp hc).elim (past_mem s t f w os _ _) (past_mem s t f w os _ _)

theorem prev (os : List Op) (h : clear t s f w os) (i : ℕ) :
    Stride.rootOK s t w.2.2 w.1 (tree f os i) w.2.1 := by
  induction os generalizing i with
  | nil => exact trivial
  | cons p os ih =>
    cases i with
    | zero => exact current s t w f os p h.1
    | succ i => exact ih h.2 i

theorem self_test (bits : ℕ → Bool) (m : ℕ) (h : clear t s f w (chain (m+1))) :
    Stride.passes s t w bits f m := by
  rw [chain_step] at h
  exact ⟨current s t w f (chain m) (0,0) h.1,.inr (prev s t w f _ h.2 0)⟩

theorem earlier_clear (m k : ℕ) (h : clear t s f w (chain m)) (hle : k ≤ m) :
    clear t s f w (chain k) := by
  induction m with
  | zero => rwa [Nat.eq_zero_of_le_zero hle]
  | succ m ih =>
    rcases hle.eq_or_lt with he|hl
    · rwa [he]
    rw [chain_step] at h
    exact ih h.2 (by omega)

theorem paid (bits : ℕ → Bool) (m : ℕ) (h : clear t s f w (chain (m+1)))
    (hi : Aggregate.good s t bits f (chain m) w 0)
    (ho : ¬ Aggregate.good s t bits f (chain (m+1)) w 0) :
    Stride.nextPaid s t w bits f m := by
  refine ⟨?_,self_test s t w f bits m h⟩
  rw [chain_step] at ho
  unfold Aggregate.good at hi ho
  rw [eval_tree] at hi ho
  exact ⟨hi,ho⟩

end Circuit.Signed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
