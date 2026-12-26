module
public import FormalProof4FHE.TFHE.PBSAggregateStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Aggregate
open Triple.Dormant Energy

open Circuit Circuit.Double Circuit.Four

variable (t : Twiddles) (bits : Fin 1 → Bool) (rows : RowLaws stock)

theorem prefix_tests (v : Batch 1) (h : ¬ unavailable t bits v) (d : ℕ) (hd : d < 4) :
    test (secret v.1) t (Shared.Circuit.source bits) (Circuit.inputs bits v.1 v.2.1)
      (chain d) (0,0) v.2.2 := by
  obtain ⟨hb,hn⟩ := not_or.mp h
  obtain ⟨hs,hf⟩ := not_or.mp hn
  let u := Circuit.inputs bits v.1 v.2.1
  let P := fun n => tree u (chain n) 0
  let F := fun n => Free (record (withRing (secret v.1) v.2.2.1) t v.2.2.2.2 (P n) (P n) v.2.2.2.1)
  have h₀ : F 0 := available _ (not_not.mp (not_or.mp hb).1)
  have h₁ : F 1 := not_not.mp (not_or.mp hb).2
  have h₂ : F 2 := not_not.mp (fun he => hs ⟨hb,he⟩)
  have h₃ : F 3 := not_not.mp (fun he => hf ⟨hb,hs,he⟩)
  interval_cases d
  · exact Or.inl ⟨h₀,Or.inr ⟨trivial,Or.inl rfl⟩⟩
  · exact Or.inl ⟨h₁,Or.inr ⟨h₀,Or.inl rfl⟩⟩
  · exact Or.inl ⟨h₂,Or.inr ⟨h₁,Or.inl rfl⟩⟩
  · exact Or.inl ⟨h₃,Or.inr ⟨h₂,Or.inl rfl⟩⟩

theorem prefix_residual (v : Batch 1) (d : ℕ) (hd : d ≤ 4)
    (h : residual48 t bits (chain d) v) : unavailable t bits v := by
  by_contra hf
  induction d with
  | zero => exact False.elim h.2.2
  | succ d ih =>
    have hp := h.2.2
    rw [chain_step,untested] at hp
    exact ih (by omega) ⟨h.1,h.2.1,hp.resolve_right
      (fun he => he.2.2 (prefix_tests t bits v hf d hd))⟩

/-- One joint probability for the input and all outputs, using one key.
This includes the four successive self-NANDs on the same input wire. -/
theorem prefix48 (d : ℕ) (hd : d ≤ 4) :
    (stockLaw rows 1).real (Set.ofPred (failed48 t bits (chain d))) ≤ 5/2^44 := by
  have hr := (measureReal_mono (s₁ := Set.ofPred (residual48 t bits (chain d)))
      (fun v h => prefix_residual t bits v d hd h)).trans
    (unavailable_bound t bits rows)
  have ha : (1:ℝ)/2^630 ≤ 1/2^80 := by gcongr <;> norm_num
  refine (circuit48 rows t bits (chain d)).trans ((add_le_add
    (add_le_add_left (add_le_add_left (add_le_add_right ha _) _) _) hr).trans ?_)
  rw [chain,List.length_replicate]
  have hh : (d:ℝ) ≤ 4 := by exact_mod_cast hd
  push_cast
  linarith

end Aggregate
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
