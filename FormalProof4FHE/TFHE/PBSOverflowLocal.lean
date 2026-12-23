module
public import FormalProof4FHE.TFHE.PBSOverflowChain
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Overflow
open Triple.Dormant
open Merge (Frame Key state)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable {d e : ℕ}

/-- Both operands are the very same ciphertext. This flag imposes only
the input radius and the active binary key test. -/
def fault (d : ℕ) (i : ℕ) (k : Key) (z : Frame) :=
  Paired.reject t (Merge.intended b i) (Merge.intended b i) d (z,z) k

def visited (d : ℕ) (L : Finset ℕ) (w : Key × Inputs 1) :=
  ∃ i ∈ L, fault t b d i w.1 (state t b i w.1 w.2)

theorem reference (h : Mixed.witness d e) (i : ℕ) :
    (𝔼 z, (μ).real {k | fault t b d i k z}) ≤ 1/2^e :=
  Mixed.self_bound rows t _ h

theorem pooled (h : Mixed.witness d e) (L : Finset ℕ) (j : ℕ)
    (hL : ∀ i ∈ L, i ≤ j) {a : ℝ} (ha : 0 ≤ a) :
    ((μ).prod ν).real (Set.ofPred (visited t b d L)) ≤
      a * (L.card * (1/2^e)) + value rows t b j a := by
  have hc := family μ ν (fun _ _ => True) (state t b j) L (fault t b d)
    (state t b) (fun i k => (Merge.advanceState t k)^[j-i])
    ha (fun i hi k x _ => future t b k x _ _ (hL i hi))
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (hc.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ ha) le_rfl))
  · exact fun _ hw => ⟨trivial,hw⟩
  exact (Finset.sum_le_sum (s := L) (fun i _ => reference rows t b h i)).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul])
end Circuit.Overflow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
