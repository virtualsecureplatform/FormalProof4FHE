module
public import FormalProof4FHE.TFHE.PBSTiltLocal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Smooth
open Double Triple.Dormant Fiber
/-- Half-open intervals in a 32-bit torus word. -/
def band (w : ℕ) (x : ℤ) := ∃ e : ℤ, 0 ≤ e ∧ e < w ∧ x ≡ e [ZMOD 2^32]

theorem band.congr {w : ℕ} {x y : ℤ} (h : band w x) (hxy : y ≡ x [ZMOD 2^32]) :
    band w y := by
  obtain ⟨e,he,ht,hu⟩ := h
  exact ⟨e,he,ht,hxy.trans hu⟩

abbrev Grid := Fin 33554432

def slice {l : ℕ} (x : ℤ) (i : Fin l) (j : Grid) :=
  ∃ e : ℤ, x + 128*j.val ≡ e [ZMOD 2^32] ∧ e/128 = i.val

theorem unique {l : ℕ} (x : ℤ) (i : Fin l) (j k : Grid)
    (hj : slice x i j) (hk : slice x i k) : j = k := by
  obtain ⟨u,hu,he⟩ := hj
  obtain ⟨v,hv,hf⟩ := hk
  have ht := hu.sub hv
  rw [show x + (128:ℤ)*j.val - (x + 128*k.val) =
    128 * ((j.val:ℤ)-k.val) by ring] at ht
  norm_num [Int.ModEq] at ht
  apply Fin.ext
  omega

theorem count (x : ℤ) (l : ℕ) :
    (𝔼 j : Grid, flag (band (128*l) (x + 128*j.val))) ≤ (l:ℝ)/33554432 := by
  refine le_trans ?_ ((Four.sum_bound (slice (l := l) x)
    (fun i => Five.unique_bound _ (unique x i))).trans ?_)
  · apply Finset.expect_le_expect
    intro j _
    apply monoFlag
    rintro ⟨e,hl,hh,he⟩
    refine ⟨⟨(e/128).toNat,by omega⟩,e,he,?_⟩
    simp only
    omega
  rw [Fintype.card_fin,Fintype.card_fin]
  push_cast
  exact le_of_eq (by ring)

theorem adjust (x y z δ : ℤ) (w l : ℕ) (h : w + 68 ≤ 128*l)
    (j : Grid) (hd : |δ| ≤ 34) (hv : y ≡ x + 128*j.val + δ [ZMOD 2^32])
    (hy : band w (y+z)) : band (128*l) (x+z+34 + 128*j.val) := by
  obtain ⟨e,he,hh,hu⟩ := hy
  rw [abs_le] at hd
  refine ⟨e-δ+34,by omega,by omega,?_⟩
  have hb := ((hv.symm.add_right z).trans hu).sub_right δ
  rw [show x + z + 34 + 128*j.val = x + 128*j.val + δ + z - δ + 34 by ring]
  exact hb.add_right 34
end Circuit.Smooth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
