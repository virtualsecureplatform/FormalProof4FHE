module
public import FormalProof4FHE.TFHE.PBSCoincideMatch
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Coincide
open Triple.Dormant Double Fiber
abbrev Short := RoundIdx → Fin 1024
def change (u : Short) : Vector := fun i => ⟨32*(u i).val,by omega⟩

theorem angle_shift (x a : Z) (b : ℤ) (h : a = x + (32*b:ℤ)) :
    nearest a.val 5 ≡ nearest x.val 5 + b [ZMOD 2048] := by
  have he := congrArg Fin.val h
  rw [Fin.val_add,Fin.val_intCast] at he
  norm_num [nearest,halfStep,Int.ModEq]
  omega

theorem opposite_turn (s : Setup stock) (r : RowWords) (x y : Cipher) (W : SwitchMasks)
    (d : Direction) (hx : coeff x d = 1) (hy : coeff y d = -1)
    (u : Short) (h : same s r x y (W + move d (change u))) (i : RoundIdx) :
    nearest (mask s (keyErrors r) x W i).val 5 + (u i).val ≡
      nearest (mask s (keyErrors r) y W i).val 5 + (-(u i).val:ℤ) [ZMOD 2048] := by
  have hu : change u i = (32*((u i).val:ℤ):ℤ) := by
    apply Fin.ext
    simp only [change,Fin.val_intCast]
    omega
  have hl := delta s (keyErrors r) x W d (change u) (some i)
  have hr := delta s (keyErrors r) y W d (change u) (some i)
  simp only [hx,hy,one_mul,neg_one_mul,changeAt,hu] at hl hr
  have he := Transport.same h i
  refine Int.ModEq.trans (angle_shift _ (mask s (keyErrors r) x (W + move d (change u)) i) _ hl).symm ?_
  rw [he]
  refine angle_shift _ _ _ ?_
  rw [mul_neg,Int.cast_neg]
  exact hr

set_option exponentiation.threshold 8192 in
theorem opposite_bound (s : Setup stock) (r : RowWords) (x y : Cipher) (ho : opposite x y) :
    (𝔼 V, flag (same s r x y V)) ≤ 1/2^6300 := by
  obtain ⟨d,hx,hy⟩ := ho
  apply perm_bound _ (fun u => Equiv.addRight (move d (change u)))
  intro W
  refine (Five.unique_bound _ ?_).trans ?_
  · intro u v hu hv
    funext i
    apply Fin.ext
    have ha := opposite_turn s r x y W d hx hy u hu i
    have hb := opposite_turn s r x y W d hx hy v hv i
    have h := ha.sub hb
    simp only [add_sub_add_left_eq_sub] at h
    unfold Int.ModEq at h
    omega
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,show stock.n = 630 by rfl]
  norm_num
end Circuit.Coincide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
