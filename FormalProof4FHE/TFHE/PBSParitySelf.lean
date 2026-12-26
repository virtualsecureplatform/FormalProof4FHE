module
public import FormalProof4FHE.TFHE.PBSParityJoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (tail : List Op)

theorem diagonal {p q : ℕ} (H : Hybrid.Budget d p q) (g : ℕ) (hg : g ≤ 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d (chain g))) ≤
      1/2^249 + 4096*(1/2^q) := by
  have hn : (chain g).length ≤ 4096 := by simpa [chain] using hg
  refine (circuit t d bits rows (chain g) H (Fiber.self_linked g) (by omega)).trans ?_
  rw [no_pairs]
  simp only [Hybrid.estimate,Nat.cast_zero,zero_mul,sub_zero,zero_add]
  exact add_le_add ((reserve_mono hn).trans first4096)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity))

theorem self42 (g : ℕ) (hg : g ≤ 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 (chain g))) ≤ 1/2^180 :=
  (diagonal t 42 bits rows Hybrid.budget42 g hg).trans (by norm_num)

theorem self44 (g : ℕ) (hg : g ≤ 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 44 (chain g))) ≤ 1/2^182 :=
  (diagonal t 44 bits rows Hybrid.budget44 g hg).trans (by norm_num)

theorem self46 (g : ℕ) (hg : g ≤ 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 46 (chain g))) ≤ 1/2^163 :=
  (diagonal t 46 bits rows Hybrid.budget46 g hg).trans (by norm_num)

theorem self48 (g : ℕ) (hg : g ≤ 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 (chain g))) ≤ 1/2^146 :=
  (diagonal t 48 bits rows Hybrid.budget48 g hg).trans (by norm_num)

theorem self55 (g : ℕ) (hg : g ≤ 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 55 (chain g))) ≤ 1/2^101 :=
  (diagonal t 55 bits rows Hybrid.budget55 g hg).trans (by norm_num)

theorem self69 (g : ℕ) (hg : g ≤ 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 69 (chain g))) ≤ 1/2^48 :=
  (diagonal t 69 bits rows Hybrid.budget69 g hg).trans (by norm_num)

theorem self72 (g : ℕ) (hg : g ≤ 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 (chain g))) ≤ 1/2^40 :=
  (diagonal t 72 bits rows Hybrid.budget72 g hg).trans (by norm_num)
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
