module
public import FormalProof4FHE.TFHE.PBSFiberLocal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fiber
open Double Triple.Dormant
set_option exponentiation.threshold 1024

theorem self_linked (d : ℕ) : linked (chain d) := by
  induction d with
  | zero => exact trivial
  | succ d ih =>
    rw [chain_step,linked]
    exact ⟨.inr (.inl rfl),ih⟩

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem residual_broke (os : List Op) (v : Batch (n+1))
    (h : Aggregate.residual48 t bits os v) : broke bits t os v := by
  induction os with
  | nil => exact False.elim h.2.2
  | cons o os ih =>
    intro hp
    rw [prior,History.independent] at hp
    have ht := h.2.2
    rw [Aggregate.untested] at ht
    rcases ht with hl|⟨_,_,hn⟩
    · exact ih ⟨h.1,h.2.1,hl⟩ hp.2
    exact hn (tested_of_pivot _ _ _ _ _ os o hp.2 hp.1)

theorem all_registers (os : List Op) (h : linked os) (hn : os.length ≤ 847) :
    (stockLaw rows (n+1)).real (Set.ofPred (Aggregate.failed48 t bits os)) ≤
      1/2^44 + 1/2^630 + (n+1:ℕ) * (1/2^80) + os.length * (33/2^50) := by
  have hr := (measureReal_mono (s₁ := Set.ofPred (Aggregate.residual48 t bits os))
      (fun v hv => residual_broke bits t os v hv)).trans
    (rank_bound bits rows t os h hn)
  refine (Aggregate.circuit48 rows t bits os).trans ((add_le_add_right hr _).trans ?_)
  exact le_of_eq (by ring)

theorem self (b : Fin 1 → Bool) (d : ℕ) (hn : d ≤ 847) :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t b (chain d))) ≤
      1/2^44 + 1/2^630 + 1/2^80 + (d:ℝ) * (33/2^50) := by
  simpa only [chain,List.length_replicate,Nat.zero_add,Nat.cast_one,one_mul] using
    all_registers b rows t (chain d) (self_linked d) (by simpa [chain] using hn)

theorem self29 (b : Fin 1 → Bool) (d : ℕ) (hn : d ≤ 29) :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t b (chain d))) ≤ 1/2^40 := by
  have hd : (d:ℝ) ≤ 29 := by exact_mod_cast hn
  exact (self rows t b d (by omega)).trans (by linarith)

theorem self43 (b : Fin 1 → Bool) (d : ℕ) (hd : 1 ≤ d) (hn : d ≤ 847) :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t b (chain d))) ≤ d * (1/2^43) := by
  have hh : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact (self rows t b d hn).trans (by linarith)

theorem self_local (b : Fin 1 → Bool) (d : ℕ) (hd : d < 847) :
    (stockLaw rows 1).real (Set.ofPred (localMiss b t (chain d) (0,0))) ≤ 1/2^40 := by
  apply local40
  · rw [← chain_step];exact self_linked _
  rw [List.length_cons,chain,List.length_replicate]
  exact hd

end Circuit.Fiber
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
