module
public import FormalProof4FHE.TFHE.PBSTentPoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Tent
open Double Triple.Dormant Fiber Smooth Rectangle
open Slope (Delta height)

open Slope (start Pieces)

def window (s t : ℤ) (x y w : Word) :=
  ∃ c : Pieces s t, ∃ u v : ℤ, -153344 ≤ u ∧ u < 131072 ∧ -153344 ≤ v ∧ v < 131072 ∧
    (y.val:ℤ) - x.val ≡ u-v+(Slope.code s t).val*262144 [ZMOD 2^32] ∧
    -((x.val:ℤ)) - w.val ≡ start c + u [ZMOD 2^32]

theorem small_word (x y : Space) (e : Offset) (i : Suffix) :
    ∃ u : ℤ, -153344 ≤ u ∧ u < 131072 ∧
      Rectangle.pair x (y+widen e) i ≡ expandedWord (Rectangle.pair x y i) 2 7 + u [ZMOD 2^32] := by
  obtain ⟨z,hl,hu,he⟩ := Smooth.residual (Rectangle.pair x y i)
  refine ⟨z-(e i).val,by omega,by omega,?_⟩
  unfold Rectangle.pair at he ⊢
  norm_num [Int.ModEq,Pi.add_apply,Fin.val_add,widen] at he ⊢
  omega

theorem access (x x' y w : Space) (e : Offset) (h : rect x x' y w) (i : Suffix) :
    window (Rectangle.pair x w i) (Rectangle.pair x' w i) (x i) (x' i) ((y+widen e) i) := by
  have ht := congrFun h i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply,Rectangle.label] at ht
  obtain ⟨c,hc,hg⟩ := Slope.capture (by unfold alternating Rectangle.pair;ring) ht
  obtain ⟨u,hl,hu,he⟩ := small_word x y e i
  obtain ⟨v,ha,hb,hf⟩ := small_word x' y e i
  refine ⟨c,u,v,hl,hu,ha,hb,?_,?_⟩
  · have hh := he.sub hf
    unfold Rectangle.pair at hh hg ⊢
    norm_num only [Int.ModEq] at hh hg ⊢
    omega
  rw [hc]
  exact he

def within (x : Word) (a z : ℤ) (w : Word) :=
  ∃ i : Fin (284416-z.natAbs), -((x.val:ℤ))-w.val ≡ a + (i.val:ℤ) [ZMOD 2^32]

theorem band (x : Word) (a z : ℤ) (hz : z.natAbs ≤ 284416) :
    (𝔼 w, flag (within x a z w)) ≤ (284416-z.natAbs:ℝ)/4294967296 := by
  let P := fun (i : Fin (284416-z.natAbs)) (w : Word) =>
    -((x.val:ℤ))-w.val ≡ a + (i.val:ℤ) [ZMOD 2^32]
  have h (i) : (𝔼 w, flag (P i w)) ≤ 1/Fintype.card Word := by
    apply Five.unique_bound
    intro u v hu hv
    have he := Int.ModEq.trans hu (Int.ModEq.symm hv)
    apply Fin.ext
    norm_num [Int.ModEq] at he
    omega
  refine (Four.sum_bound P h).trans ?_
  rw [Fintype.card_fin,Nat.cast_sub hz]
  norm_num [Word]
  exact le_of_eq (by ring)
end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
