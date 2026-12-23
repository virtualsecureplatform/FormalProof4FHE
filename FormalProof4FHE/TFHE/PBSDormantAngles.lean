module
public import FormalProof4FHE.TFHE.PBSDormantExtract
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096
namespace Dormant

def pos (late : Bool) (i : Fin 8) : RoundIdx :=
  ⟨i.val + (if late then 8 else 0),by change _ < 630; split <;> omega⟩

abbrev Angles := Fin 8 → Fin 2048

def offsetVec (y : Angles) : Vector := fun i =>
  ⟨32*(y ⟨i.val%8,by omega⟩).val,by omega⟩

theorem offset_pos (late : Bool) (i : Fin 8) (y : Angles) :
    (offsetVec y (pos late i)).val = 32*(y i).val := by
  have he : (⟨(pos late i).val%8,by omega⟩ : Fin 8) = i := by
    apply Fin.ext
    simp only [pos,Fin.val_mk]
    split <;> omega
  simp only [offsetVec,he]

theorem nearest_mod (x y : ℤ) (v : Z) (h : (y:Z) = (x:Z)+v)
    (n : Fin 2048) (hn : v.val = 32*n.val) :
    nearest y 5 ≡ nearest x 5 + n.val [ZMOD 2048] := by
  have he := congrArg Fin.val h
  rw [Fin.val_add,Fin.val_intCast,Fin.val_intCast,hn] at he
  norm_num [nearest,halfStep,Int.ModEq] at he ⊢
  omega

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (c : Child) (W : SwitchMasks)

def turn (u : Prefix) := angle (branchTrial s t r c u W).addr

theorem turn_shift (u : Prefix) (y : Angles) (late : Bool) (i : Fin 8) :
    turn s t r c W (Triple.shift c (offsetVec y) u) (pos late i) ≡
    turn s t r c W u (pos late i) + (y i).val [ZMOD 2048] := by
  have he := (shifted s c u (offsetVec y)).addr_shift (keyErrors r) W (some (pos late i))
  unfold turn angle
  rw [show stock.lowBits-11 = 5 by rfl]
  exact nearest_mod _ _ _ he (y i) (offset_pos late i y)

def aligned (late : Bool) (target : RoundIdx → ℤ) (u : Prefix) :=
  ∀ i, (turn s t r c W u (pos late i) - target (pos late i)) % 2048 = 0

theorem eight (late : Bool) (target : RoundIdx → ℤ) :
    (𝔼 u, flag (aligned s t r c W late target u)) ≤ 1/2^80 := by
  apply perm_bound _ (fun y => Triple.shift c (offsetVec y))
  intro u
  apply unique_average
  · intro y z hy hz
    funext i
    apply Fin.ext
    have h₁ := turn_shift s t r c W u y late i
    have h₂ := turn_shift s t r c W u z late i
    have h₃ := hy i
    have h₄ := hz i
    unfold Int.ModEq at h₁ h₂
    omega
  · rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    decide

theorem started_early (u : Prefix) (h : ¬ aligned s t r c W false 0 u) :
    (branchTrial s t r c u W).started 8 := by
  unfold aligned at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  refine ⟨pos false i,i.isLt,initial_live _ _ ?_⟩
  simpa only [turn,Pi.zero_apply,sub_zero] using hi

end Dormant
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
