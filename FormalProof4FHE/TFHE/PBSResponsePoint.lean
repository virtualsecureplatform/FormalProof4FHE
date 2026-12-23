module
public import FormalProof4FHE.TFHE.PBSResponseTarget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Response
open Triple.Dormant
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (k : Fixed)

theorem unique_angle (u : Vector) {a b : Merge.Off}
    (he : Transport.angles (u + Merge.perturb a) = Transport.angles (u + Merge.perturb b)) :
    a = b := by
  funext i
  apply Fin.ext
  have ht := congrArg Fin.val (congrFun he i)
  simp only [Transport.angles,Pi.add_apply,Fin.val_add,Merge.perturb] at ht
  have hv := (u i).isLt
  have hx := (a i).isLt
  have hy := (b i).isLt
  omega

theorem angle (y : Transport.Angles) :
    (𝔼 u, flag (Transport.angles u = y)) ≤ 1/(Fintype.card Merge.Off:ℝ) := by
  apply perm_bound _ (fun a => Equiv.addRight (Merge.perturb a))
  intro u
  exact Five.unique_bound _ fun a b h h' => unique_angle u (h.trans h'.symm)

def cap : ℝ := 2786 / Fintype.card Frame

theorem cap_pos : 0 < cap := by unfold cap;positivity

theorem atom (c : Cipher) (h : active c) (y : Frame) :
    (𝔼 W, flag (Merge.frame t (attach k W) c = y)) ≤ cap := by
  rw [integrate t k c h (fun z _ => flag (z = y))]
  simp only [Fintype.expect_const]
  refine (Finset.expect_le_expect fun u _ => monoFlag fun he =>
    show Transport.angles u = y.2 from (target_angles k c h u).symm.trans
      (congrArg Prod.snd he)).trans ((angle y.2).trans ?_)
  rw [cap,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast Merge.size
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
