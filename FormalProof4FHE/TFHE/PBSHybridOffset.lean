module
public import FormalProof4FHE.TFHE.PBSHybridBoth
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows (n+1)
local notation "μ" => Merge.keys rows

variable (os : List Op) (o : Op)

abbrev Offset := Suffix → Fin 16384
def bump (j : Fin (n+1)) (b : ℕ) (u : Offset) : MasksIn (n+1) :=
  fun l => (0, if l = j then fun i => ⟨b * (u i).val % 2^32,by omega⟩ else 0)

def slope (i : ℕ) (j : Fin (n+1)) (b : ℕ) : ℤ :=
  if i < os.length then 0 else if Fin.ofNat (n+1) (i-os.length) = j then b else 0

theorem slopes (n : ℕ) (ho : ¬computed os o) :
    ∃ (j : Fin (n+1)) (b : ℕ), slope os o.1 j b + slope os o.2 j b = 262144 := by
  let l := Fin.ofNat (n+1) (o.1-os.length)
  let r := Fin.ofNat (n+1) (o.2-os.length)
  by_cases ha : o.1 < os.length
  · have hb := show ¬o.2 < os.length from fun h => ho ⟨ha,h⟩
    exact ⟨r,262144,by simp [slope,ha,hb,r]⟩
  by_cases hb : o.2 < os.length
  · exact ⟨l,262144,by simp [slope,ha,hb,l]⟩
  by_cases h : r = l
  · unfold r l at h
    exact ⟨l,131072,by simp only [slope,ha,hb,ite_false,l,h,ite_true]; norm_num⟩
  unfold r l at h
  exact ⟨l,262144,by simp only [slope,ha,hb,ite_false,l,h,ite_true]; norm_num⟩

theorem offset (i : ℕ) (z : Frame) (a : Merge.Key) (m : Inputs (n+1))
    (j : Fin (n+1)) (b : ℕ) (u : Offset) (l : Suffix) :
    Layer.rearWord (picked t bits os i z a (m.1 + bump j b u,m.2)) l ≡
      Layer.rearWord (picked t bits os i z a m) l + slope os i j b * (u l).val [ZMOD 2^32] := by
  by_cases h : i < os.length
  · simp [picked,slope,h]
  simp only [picked,h,ite_false,slope,Layer.rearWord,Circuit.inputs,encrypt_rear]
  by_cases he : Fin.ofNat (n+1) (i-os.length) = j
  · simp only [he,ite_true,bump,Pi.add_apply]
    norm_num [Int.ModEq,rightMask,Fin.val_add]
    omega
  simp only [bump,Pi.add_apply,he,ite_false]
  simp [rightMask]

def ask (z y : Frame) (a : Merge.Key) (m : Inputs (n+1)) := Native.combine .nand
  (picked t bits os o.1 z a m) (picked t bits os o.2 (second o z y) a m)
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
