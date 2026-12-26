module
public import FormalProof4FHE.TFHE.PBSConeShare
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cone
open Double Triple.Dormant

/-- After d self-NANDs, k+1 consumers all NAND that last wire with itself.
The same single encrypted input is used when d=0. -/
def fan (d : ℕ) : ℕ → List Op
  | 0 => chain (d+1)
  | k+1 => (k+1,k+1)::fan d k

theorem fan_length (d k : ℕ) : (fan d k).length = d+1+k := by
  induction k with
  | zero => simp [fan,chain]
  | succ k ih => rw [fan,List.length_cons,ih];omega

set_option exponentiation.threshold 1024

theorem nofind (os : List Op) : find os (0,0) = none := by cases os <;> rfl

theorem cache_chain (d : ℕ) :
    (compress 0 (chain d)).code = chain d ∧ (compress 0 (chain d)).index 0 = 0 := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    rw [chain_step,compress]
    simp [includeGate,rename,ih.1,ih.2,nofind,Shared.Circuit.push]

theorem cache_fan (d k : ℕ) :
    (compress 0 (fan d k)).code = chain (d+1) ∧
    (compress 0 (fan d k)).index (k+1) = 1 := by
  induction k with
  | zero =>
    rw [fan,chain_step,compress]
    obtain ⟨hc,hi⟩ := cache_chain d
    simp [includeGate,rename,hc,hi,nofind,Shared.Circuit.push]
  | succ k ih =>
    rw [fan,compress]
    have hf : find (chain (d+1)) (1,1) = some 0 := by
      rw [chain_step,find]
      simp
    simp [includeGate,rename,ih.1,ih.2,hf,Shared.Circuit.push]

variable (bits : Fin 1 → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem fan_bound (d k : ℕ) (hd : d < 847) :
    (stockLaw rows 1).real {v | Layer.missed bits t v (fan d k)} ≤
      1/2^44 + 1/2^630 + (d+1:ℝ) * (1/2^79 + 33/2^50) := by
  refine (measureReal_mono (s₂ := {v | Layer.missed bits t v (distinct 0 (fan d k))})
    (fun v hv => transfer bits t v (fan d k) hv)).trans ?_
  rw [distinct,(cache_fan d k).1]
  refine (Fiber.linked_bound bits rows t _ (Fiber.self_linked (d+1)) ?_).trans ?_
  · rw [chain,List.length_replicate];exact hd
  rw [chain,List.length_replicate,Nat.cast_succ]

theorem fan40 (d k : ℕ) (hd : d < 29) :
    (stockLaw rows 1).real {v | Layer.missed bits t v (fan d k)} ≤ 1/2^40 := by
  have he : (d:ℝ) ≤ 28 := by exact_mod_cast (show d ≤ 28 by omega)
  exact (fan_bound bits rows t d k (by omega)).trans (by linarith)

end Circuit.Cone
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
