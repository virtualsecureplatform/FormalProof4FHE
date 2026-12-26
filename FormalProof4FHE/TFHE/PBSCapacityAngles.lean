module
public import FormalProof4FHE.TFHE.PBSCapacityHistory
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Capacity
open Double Triple.Dormant Fiber

/-- The entropy calculation uses products of cardinalities symbolically. -/
theorem table_size : Fintype.card SwitchMasks = 2^55601280 := by
  simp only [SwitchMasks,Suffix,RoundIdx,TorusWord,Fintype.card_fun,Fintype.card_fin,← pow_mul]
  apply congrArg (fun k : ℕ => 2^k)
  decide +kernel

theorem exact_limit {Y : Type} (w : SwitchMasks) (fs : List (SwitchMasks → Y)) :
    thin 6930 w fs ≤ 8023 := by
  have hh := cost 6930 w fs table_size.le
  omega

theorem relaxed_limit {Y : Type} (w : SwitchMasks) (fs : List (SwitchMasks → Y)) :
    thin 6929 w fs ≤ 8024 := by
  have hh := cost 6929 w fs table_size.le
  omega

variable (s : Setup stock) (t : Twiddles) (f : ℕ → Cipher) (R : RingTape) (r : RowWords)

def angles (os : List Op) (o : Op) (W : SwitchMasks) : RoundIdx → ℤ :=
  let w : Sample := (R,W,r)
  (code s t w (request s t f w os o)).2

def observations : List Op → List (SwitchMasks → RoundIdx → ℤ)
  | [] => []
  | o::os => angles s t f R r os o :: observations os

theorem steps (os : List Op) : (observations s t f R r os).length = os.length := by
  induction os with
  | nil => rfl
  | cons o os ih => rw [observations,List.length_cons,List.length_cons,ih]

theorem angle_limit (os : List Op) (W : SwitchMasks) :
    thin 6929 W (observations s t f R r os) ≤ 8024 :=
  relaxed_limit _ _

end Circuit.Capacity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
