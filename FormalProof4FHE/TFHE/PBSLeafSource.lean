module
public import FormalProof4FHE.TFHE.PBSLeafSpan
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Leaf
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Folded (Entries price)
open Signed (Fingerprint marks)
variable (b : Bool)

def report (a : Cipher) (x : Space) :=
  marks (History.combine b (encode x) a)

theorem read_back (x : Cipher) (i : Suffix) :
    encode (Smooth.suffix x) (some (rear i)) = x (some (rear i)) := by
  have h := congrFun (recover (Smooth.suffix x)) (rearAt i)
  simp only [Smooth.suffix,Chronology.invol] at h
  exact BitVec.eq_of_toNat_eq (congrArg Fin.val h)

theorem report_eq (a x : Cipher) :
    report b a (Smooth.suffix x) = marks (History.combine b x a) := by
  have he (i : Suffix) :
      History.combine b (encode (Smooth.suffix x)) a (some (rear i)) =
      History.combine b x a (some (rear i)) := by
    cases b <;> simp [History.combine,Native.combine,read_back]
  funext d
  simp only [report,marks,coeff,he]

def sharp {α : Type} [Fintype α] (F : RingTape → α → Space) :=
  ∀ (m : ℕ) (reuse : Bool) (a : RingTape → Cipher) (T : RingTape → Entries m → Fingerprint),
    (𝔼 R, 𝔼 u, flag (∃ i, report reuse (a R) (F R u) = T R i)) ≤ price m / 2048

theorem output (s : Setup stock) (t : Twiddles) (r : RowWords) (j : Fin 2048) :
    sharp (Smooth.sample s t r j) := by
  intro m reuse a T
  simp only [Smooth.sample,report_eq]
  exact Folded.mark_cell s t r reuse a j T (Folded.positive _).le (Folded.capacity _)

def delta (u : Hybrid.Offset) : Space :=
  fun i => ⟨(if b then 131072 else 262144) * (u i).val % 2^32,by omega⟩

theorem word (x : Space) (i : Suffix) :
    Five.word (rearAt i) (encode x) = (x i).val := by
  exact congrArg (fun w : Word => (w.val:ℤ)) (congrFun (recover x) i)

theorem translate (x : Space) (u : Hybrid.Offset) (a : Cipher) (i : Suffix) :
    Five.word (rearAt i) (History.combine b (encode (x + delta b u)) a) ≡
    Five.word (rearAt i) (History.combine b (encode x) a) - 262144*(u i).val [ZMOD 2^32] := by
  let j := rearAt i
  have he (z : Space) : Five.word j (History.combine b (encode z) a) ≡
      -((z i).val:ℤ) - (if b then ((z i).val:ℤ) else Five.word j a) [ZMOD 2^32] := by
    rw [← word]
    cases b <;> exact Layer.entry_nand _ _ _
  refine (he _).trans (Int.ModEq.trans ?_ ((he x).sub_right _).symm)
  cases b <;> norm_num [Int.ModEq,delta,Fin.val_add] <;> omega

theorem separated (x : Space) (a : Cipher) (u v : Hybrid.Offset)
    (h : report b a (x + delta b u) = report b a (x + delta b v)) : u = v := by
  funext i
  let j := rearAt i
  let c := fun w => History.combine b (encode (x + delta b w)) a
  obtain ⟨d,hd,hu,he⟩ := Smooth.residual (Five.word j (c u))
  obtain ⟨e,hl,hv,hf⟩ := Smooth.residual (Five.word j (c v))
  have hg := (Smooth.represented (c u) _ h j).trans (Smooth.represented (c v) _ rfl j).symm
  rw [hg] at he
  have hp := (he.sub hf).symm
  rw [sub_sub_sub_cancel_right] at hp
  have hx := hp.trans ((translate b x u a i).sub (translate b x v a i))
  apply Fin.ext
  norm_num [Int.ModEq] at hx
  omega
end Circuit.Leaf
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
