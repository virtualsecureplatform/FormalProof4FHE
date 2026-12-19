module
public import FormalProof4FHE.TFHE.PBSResponsePhase
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Response
open Triple.Dormant
variable (s : Setup stock) (x : Errors stock) (c : Cipher)

def pivot := direction ⟨[],c⟩

theorem unit (h : active c) : coeff c (pivot c) = 1 :=
  (direction_exists ⟨[],c⟩).choose_spec.2 (available c h)

/-- Finite conditional averaging over the switch masks giving the
specified response. The row error words are unchanged. -/
def fiber (u : Vector) (W : SwitchMasks) :=
  W + move (pivot c) (u - mask s x c W)

theorem realizes (h : active c) (u : Vector) (W : SwitchMasks) :
    mask s x c (fiber s x c u W) = u := by
  rw [fiber,mask_move _ _ _ _ _ _ (unit c h)]
  abel

theorem conditional (h : active c) (f : Vector → SwitchMasks → ℝ) :
    (𝔼 W, f (mask s x c W) W) = 𝔼 u, 𝔼 W, f u (fiber s x c u W) := by
  let d := pivot c
  have hv (v : Vector) :
      (𝔼 W, f (mask s x c W) W) =
        𝔼 W, f (mask s x c W + v) (W + move d v) := by
    symm
    refine Fintype.expect_equiv (Equiv.addRight (move d v)) _ _ ?_
    intro W
    exact congrArg (fun a => f a (W + move d v)) (mask_move s x c W d v (unit c h)).symm
  have he (W : SwitchMasks) :
      (𝔼 v, f (mask s x c W + v) (W + move d v)) =
        𝔼 u, f u (fiber s x c u W) := by
    apply Fintype.expect_equiv (Equiv.addLeft (mask s x c W))
    intro v
    change _ = f _ (W + move d (mask s x c W + v - mask s x c W))
    rw [add_sub_cancel_left]
    rfl
  have hh := Finset.expect_comm Finset.univ Finset.univ
    (fun v W => f (mask s x c W + v) (W + move d v))
  rw [Finset.expect_comm]
  simpa only [←hv,he,Fintype.expect_const] using hh
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
