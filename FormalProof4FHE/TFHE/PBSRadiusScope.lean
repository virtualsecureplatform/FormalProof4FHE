module
public import FormalProof4FHE.TFHE.PBSRadiusProgram
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Radius
open Double Triple.Dormant Coupled

set_option exponentiation.threshold 1024
variable {n : ℕ} {d c : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def accounted (d : ℕ) (os : List Op) (v : Batch (n+1)) :=
  ¬base os v ∧ missed bits t d v os ∧ ¬openCase bits t d v os

theorem classify (h₀ : 42 ≤ d) (hd : d ≤ 256) (os : List Op) (o : Op) (v : Batch (n+1))
    (h : accounted bits t d (o::os) v) : accounted bits t d os v ∨ paid bits t d os o v := by
  obtain ⟨hb,hm,hu⟩ := h
  have hk := (not_or.mp hb).1
  have hi := not_not.mp (not_or.mp hb).2
  by_cases ht : missed bits t d v os
  · exact .inl ⟨not_or.mpr ⟨hk,not_not.mpr hi.1⟩,ht,fun he => hu (.inl he)⟩
  have hf := first bits t h₀ hd v os o ht hm hi
  right
  by_cases hs : fits n os o
  · exact .inl ⟨hk,hf,hs⟩
  exact .inr ⟨hk,hf,not_not.mp fun hn => hu (.inr ⟨hs,ht,hf,hn⟩)⟩

theorem accounted_bound (h₀ : 42 ≤ d) (hd : d ≤ 256) (hr : Rate d c) (os : List Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (accounted bits t d os)) ≤
      ((total n os:ℝ) + os.length * (c:ℝ))/2^50 := by
  induction os with
  | nil =>
    have he : Set.ofPred (accounted bits t d []) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => h.2.1
    simp [he,total]
  | cons o os ih =>
    refine (measureReal_mono (fun v hv => classify bits t h₀ hd os o v hv)).trans
      ((measureReal_union_le _ _).trans ((add_le_add ih (paid_bound bits rows t hr os o)).trans ?_))
    rw [List.length_cons,Nat.cast_succ,total,Nat.cast_add]
    exact le_of_eq (by ring)

def price (n c : ℕ) (os : List Op) : ℝ :=
  1/2^44 + 1/2^630 + os.length * (1/2^79) + ((total n os:ℝ) + os.length * (c:ℝ))/2^50

theorem arbitrary (h₀ : 42 ≤ d) (hd : d ≤ 256) (hr : Rate d c) (os : List Op) :
    (stockLaw rows (n+1)).real {v | missed bits t d v os} ≤
      price n c os + (stockLaw rows (n+1)).real (Set.ofPred (remainder bits t d os)) := by
  have hb := (measureReal_union_le _ _).trans (add_le_add
    (base_bound rows os) (accounted_bound bits rows t h₀ hd hr os))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hb le_rfl))
  intro v hv
  by_cases hm : base os v
  · exact .inl (.inl hm)
  by_cases ho : openCase bits t d v os
  · exact .inr ⟨hm,ho⟩
  exact .inl (.inr ⟨hm,hv,ho⟩)

theorem certified (h₀ : 42 ≤ d) (hd : d ≤ 256) (hr : Rate d c) (os : List Op) (h : accepts n os) :
    (stockLaw rows (n+1)).real {v | missed bits t d v os} ≤ price n c os := by
  have he : Set.ofPred (remainder bits t d os) = ∅ :=
    Set.eq_empty_of_forall_notMem fun v hv => closed bits t os h v hv.2
  simpa only [he,measureReal_empty,add_zero] using arbitrary bits rows t h₀ hd hr os

end Circuit.Radius
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
