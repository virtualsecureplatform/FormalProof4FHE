module
public import FormalProof4FHE.TFHE.PBSMosaicVolume
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mosaic
open Double Triple.Dormant Fiber
set_option exponentiation.threshold 20000

def near (d : ℤ) (x : Z) := ∃ e : ℤ, |e| ≤ d ∧ x = (e:Z)
def around (d : ℤ) (x : Vector) := ∀ i, near d (x i)

theorem narrow (x y : ℤ) (z : Z)
    (h : near 4351 (2 * ((nearest x 16:Z) - (nearest y 16:Z)) - z)) :
    small 285278208 (2 * (x - y) - 65536*z.val) := by
  obtain ⟨e,he,hz⟩ := h
  have ha : ((2 * (nearest x 16 - nearest y 16) - (z.val:ℤ):ℤ):Z) = (e:Z) := by
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
      Fin.cast_val_eq_self] using hz
  have hb := congrArg Fin.val ha
  rw [Fin.val_intCast,Fin.val_intCast] at hb
  let k := 2 * (nearest x 16 - nearest y 16) - (z.val:ℤ) - e
  have hk : k % 65536 = 0 := by unfold k;omega
  refine ⟨2 * (x-y) - 65536*(z.val:ℤ) - 65536*k,?_,?_⟩
  · rw [abs_le] at he ⊢
    norm_num [k,nearest,halfStep]
    omega
  unfold Int.ModEq
  omega

def center (z : Vector) (i : Index) : ℤ :=
  if h : i.val < 630 then
    if i.val = 0 then 65536*(z ⟨i.val,h⟩).val else -65536*(z ⟨i.val,h⟩).val
  else 0

theorem reversed (i : Index) (h : i.val ≠ 0) :
    -i = (⟨1024-i.val,by omega⟩ : Index) := by
  apply Fin.ext
  simp only [Fin.val_neg]
  rw [ite_eq_right (show i ≠ 0 from fun h0 => h (congrArg Fin.val h0))]
end Circuit.Mosaic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
