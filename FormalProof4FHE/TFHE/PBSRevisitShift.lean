module
public import FormalProof4FHE.TFHE.PBSRevisitPath
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Revisit
open Triple.Dormant
open Merge (Key Frame advanceState)
open Backward (fits bad allowed danger mass from_keys)
variable (rows : RowLaws stock) (t : Twiddles) (z : Frame)
local notation "μ" => Merge.keys rows
set_option exponentiation.threshold 8192

open Fiber (readsLast)
open AngleCount (discount)
local notation "o" => ((0,0) : Op)

/-- The switch input may depend on the entire ring tape. Both the
other operand and the list used by the comparison are functions
of that same tape. -/
theorem blocked (s : Setup stock) (input : RingTape → ℕ → Cipher)
    (os : List Op) (p q : Op) (r : RowWords) (h : readsLast q) :
    (𝔼 R, 𝔼 W, flag (Signed.blocked s t (input R) os p q (R,W,r))) ≤
      (discount:ℝ) * Folded.price (os.length+1) := by
  refine le_trans (Finset.expect_le_expect fun R _ =>
    Folded.by_table s t (input R) os p q r h R) ?_
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro W _
  exact AngleCount.mark_list s t r (decide (q.1+q.2 = 0))
    (fun R => Fiber.side s t (input R) os q r W R)
    (fun R => Folded.selection s t (input R) os p r W R)
    (Folded.positive _).le (Folded.capacity _)

def broke (n : ℕ) (a : Key) (z : Frame) :=
  clear t z (n+1) a ∧ ¬clear t z (n+2) a

theorem step (n : ℕ) :
    mass μ (broke t n) ≤ (discount:ℝ) * Folded.price (n+1) := by
  rw [from_keys]
  refine Parallel.from_rows rows _ (mul_nonneg AngleCount.positive.le (Folded.positive _).le)
    (fun k r => Finset.expect_le Finset.univ_nonempty (fun z _ => ?_))
  have he : (chain n).length = n := List.length_replicate
  have hh := blocked t (secret k) (fun R => seed t z k R r) (chain n) o o r
    (Or.inl rfl)
  rw [he] at hh
  refine le_trans ?_ hh
  refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun W _ => monoFlag ?_
  rintro ⟨h₁,h₂⟩
  rw [clear,chain_step] at h₁
  rw [clear,chain_step,chain_step] at h₂
  exact ⟨h₁.1,fun hp => h₂ ⟨hp,h₁⟩⟩
end Circuit.Revisit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
