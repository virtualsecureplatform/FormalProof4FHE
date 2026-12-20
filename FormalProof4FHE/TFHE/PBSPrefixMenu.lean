module
public import FormalProof4FHE.TFHE.PBSPrefixPrior
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Prefix
open Double Triple.Dormant Transcript
open scoped Classical
variable {n : ℕ} (cs : Fin n → Cipher) (j : Fin n)
set_option exponentiation.threshold 18000

open Signed (marks Fingerprint)

def targets (m : ℕ) := Finset.univ.image (Parity.menu m (prev cs j))

theorem listed (m : ℕ) (hm : j.val ≤ m) (h : ¬ step cs j) :
    marks (cs j) ∈ targets cs j m := by
  obtain ⟨i,hi⟩ := Parity.listed m (prev cs j) ((size cs j).trans_le hm) (cs j) h
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi.symm⟩

theorem length (m : ℕ) : ((targets cs j m).card:ℝ) ≤ Folded.size m := by
  have hs : (targets cs j m).card ≤ ⌊Folded.size m⌋₊ :=
    Finset.card_image_le.trans (by rw [Finset.card_univ,Fintype.card_fin])
  exact (Nat.cast_le.mpr hs).trans (Nat.floor_le (by unfold Folded.size;positivity))

theorem room : Folded.size 5144 ≤ 2^5362 := by
  norm_num [Folded.size]
end Circuit.Prefix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
