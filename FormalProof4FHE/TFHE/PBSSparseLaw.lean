module
public import FormalProof4FHE.TFHE.PBSSparseLoss
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sparse
open Double Triple.Dormant Transcript
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (bs : List Op) (b m h : ℕ)
set_option exponentiation.threshold 18000

def risk (os : List Op) (b : ℕ) := Hybrid.mean rows fun a : Hybrid.Base n =>
  𝔼 u, flag (small (issued t a.1 (Hybrid.input bits a) os.reverse u) b)

theorem flex (os : List Op) (hl : Fiber.linked os)
    (hc : ∀ j : Fin os.reverse.length, (earlier j b).card ≤ 2^Pair.room m) (he : m+2*h ≤ 2690) :
    risk rows bits t os b ≤ os.length * (1/2^190 + 1/2^h) := by
  have hr := Hybrid.mean_le rows (fun a : Hybrid.Base n =>
    whole t os.reverse b m a.1 (Hybrid.source bits) (Hybrid.input bits a) (by simpa) hc)
  simp only [List.reverse_reverse,Hybrid.mean_add,Hybrid.mean_mul] at hr
  refine hr.trans ?_
  rw [List.length_reverse,mul_add]
  exact add_le_add (Logged.loss_bound t 42 bits rows Hybrid.budget42 os)
    (mul_le_mul_of_nonneg_left (mean_rate (n:=n) rows t m h he) (by positivity))

theorem upper (os : List Op) (hl : Fiber.linked os)
    (hc : ∀ j : Fin os.reverse.length, (earlier j b).card ≤ 2^m) (he : m+2*h ≤ 2690) :
    risk rows bits t os b ≤ os.length * (1/2^190 + 1/2^h) :=
  flex rows bits t b m h os hl
    (fun j => (hc j).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))) he
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
