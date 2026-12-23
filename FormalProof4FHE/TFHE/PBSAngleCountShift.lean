module
public import FormalProof4FHE.TFHE.PBSAngleCountStep
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.AngleCount
open Triple.Dormant Double Fiber
variable (s : Setup stock) (t : Twiddles) (r : RowWords)
    (i : Fin 2048) (q : Trial) (R : RingTape) (k : RoundIdx) (u : Vector)
local notation "p" => (fun v => refTrial s t r v i)
local notation "P" => (p u)

/-- Translation of a single coordinate in the counting space. -/
def vary (b : Fin 2048) : Equiv.Perm Vector :=
  Equiv.addRight (fun a => if a = k then ((32*(b.val:ℤ):ℤ) : Z) else 0)

theorem earlier (b : Fin 2048) (a : RoundIdx) (h : a.val < k.val) :
    vary k b u a = u a := by
  have ha : a ≠ k := Fin.ne_of_val_ne (ne_of_lt h)
  simp only [vary,Equiv.coe_addRight,Pi.add_apply,ha,ite_false,add_zero]

theorem unique (b c : Fin 2048)
    (hb : matchAt s t r i q R k (vary k b u)) (hc : matchAt s t r i q R k (vary k c u)) :
    b = c := by
  have he := same_angle s t r i q R k _ _ (fun a ha =>
    (earlier k u b a ha).trans (earlier k u c a ha).symm) hb hc
  have ha (d : Fin 2048) :
      nearest (vary k d u k).val 5 ≡ nearest (u k).val 5 + d.val [ZMOD 2048] := by
    apply Coincide.angle_shift
    simp [vary]
  have h₁ := ha b
  have h₂ := ha c
  unfold Int.ModEq at h₁ h₂
  apply Fin.ext
  omega

theorem invariant (b : Fin 2048) :
    (p (vary k b u)).state R k.val = (P).state R k.val :=
  past s t r i R _ _ _ k.isLt.le (earlier k u b)

end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
