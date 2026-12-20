module
public import FormalProof4FHE.TFHE.PBSGreedyDetect
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Greedy
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
variable {n : ℕ} (cs : Fin n → Cipher) (j : Fin n)
set_option exponentiation.threshold 18000

variable (I : Finset (Fin n)) (m : ℕ)

open Signed (marks Fingerprint)

def menu (L : List Cipher) := Finset.univ.image (Parity.menu L.length L)
def slack (v : ℕ) : ℝ := (7/8)^(5267-v)

theorem listed (L : List Cipher) {x : Cipher} (h : ¬ Free ⟨L,x⟩) : marks x ∈ menu L := by
  obtain ⟨i,hi⟩ := Parity.listed _ L le_rfl x h
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi.symm⟩

theorem capacity (L : List Cipher) (h : L.length < 5268) (hm : L.length ≤ m) :
    ((menu L).card:ℝ) ≤ 2^5413 * slack m^2 := by
  have hs : (menu L).card ≤ ⌊Folded.size L.length⌋₊ :=
    Finset.card_image_le.trans (by rw [Finset.card_univ,Fintype.card_fin])
  refine (Nat.cast_le.mpr hs).trans ((Nat.floor_le (by unfold Folded.size;positivity)).trans ?_)
  have hi : Folded.size 5267 ≤ 2^5413 := by norm_num [Folded.size]
  have he : Folded.size L.length = Folded.size 5267 * (3/4)^(5267-L.length) := by
    unfold Folded.size
    rw [mul_assoc,←pow_add,show 5516-5267+(5267-L.length) = 5516-L.length by omega]
  rw [he,slack,pow_right_comm (7/8:ℝ)]
  refine mul_le_mul hi ?_ (by positivity) (by positivity)
  exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
    (Nat.sub_le_sub_left hm 5267)).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
end Circuit.Greedy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
