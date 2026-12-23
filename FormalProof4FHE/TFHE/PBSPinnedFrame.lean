module
public import FormalProof4FHE.TFHE.PBSPinnedConditional
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pinned
open Triple.Dormant Nibble
open Merge (Frame)
open Response (Fixed attach)
open Hybrid (Registers)
variable (t : Twiddles) (k : Response.Fixed)
variable (f : Registers) (os : List Op) (o : Op) (W : SwitchMasks)
variable {ι : Type} (P : ι → ℕ) (C : Cells)
open scoped Classical

open Response (target target_eq draw)

theorem active_of_ready {L : HistoryLog} {n : ℕ} {c : Cipher}
    (h : ready P L n c) : active c := by
  obtain ⟨J,D,_,_,_,_,gain⟩ := h
  obtain ⟨u,hu,he⟩ := gain 0
  simp only [Fin.val_zero,pow_zero,one_mul] at he
  by_contra hi
  have hz (i : Suffix) (j : Fin stock.ksRows) :
      ksDigit stock (c (some (rear i))).toNat j = 0 := not_not.mp fun hn => hi ⟨i,j,hn⟩
  apply hu.ne_zero
  rw [←he]
  simp only [coeff,hz,show digitSign 0 = 0 by rfl,Int.cast_zero,zero_mul,
    Finset.sum_const_zero,neg_zero]

def frameAt (b : Book) (V : SwitchMasks) := Merge.frame t (attach k V) (Hybrid.query b.regs o)

theorem frames (hc : supported P C) (F : Book → Frame → ℝ) :
    (𝔼 V, let b := replay t k f C os V; flag (enabled P os.length o b) * F b (frameAt t k o b V)) =
      𝔼 V, let b := replay t k f C os V; flag (enabled P os.length o b) * 𝔼 U, F b (frameAt t k o b U) := by
  refine Eq.trans ?_ ((condition t k f os o P C hc
    (fun b u => F b (target k (Hybrid.query b.regs o) u))).trans ?_)
  · refine Finset.expect_congr rfl fun V _ => ?_
    let b := replay t k f C os V
    by_cases h : enabled P os.length o b
    · exact congrArg (fun z => flag (enabled P os.length o b) * F b z)
        (target_eq t k _ (active_of_ready P h) V).symm
    simp only [flag_false (show ¬enabled P os.length o (replay t k f C os V) from h),zero_mul]
  refine Finset.expect_congr rfl fun V _ => ?_
  let b := replay t k f C os V
  by_cases h : enabled P os.length o b
  · have hh := Response.integrate t k _ (active_of_ready P h)
      (fun y _ => F b y)
    simp only [Fintype.expect_const] at hh
    exact congrArg (_ * ·) hh.symm
  simp only [flag_false (show ¬enabled P os.length o (replay t k f C os V) from h),zero_mul]
end Circuit.Pinned
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
