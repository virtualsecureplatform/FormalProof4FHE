module
public import FormalProof4FHE.TFHE.PBSStoppedEvent
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Stopped
open Triple.Dormant Hybrid
open Merge (Frame)
open Hybrid (Bits Registers)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed) (v : Bits) (f : Registers)
variable (o : Op) (tail : List Op)
variable (y : Frame) (r : Outcome)
local notation "T" => future t d k v f o tail y

theorem invariant_group (W : SwitchMasks) (a : Direction) (u : Vector) (ha : covers r.1 a) :
    T (W + move a u) = r ↔ T W = r := by
  have he := show ∀ V z, T V = r → T (V + move a z) = r from
    fun V z h => (locked t d k v f o tail y V a z (by rw [h]; exact ha)).trans h
  refine ⟨fun h => ?_,he W u⟩
  have h₁ := he (W + move a u) (-u) h
  rw [show move a (-u) = -(move a u) from by funext i j l m; simp [move]; rfl,add_neg_cancel_right] at h₁
  exact h₁

theorem shift_mean (ha : active (Hybrid.query f o))
    (a : Direction) (hc : coeff (Hybrid.query f o) a = 1) (W : SwitchMasks) :
    (𝔼 u, flag (now t k f o y (W + move a u))) = 𝔼 V, flag (now t k f o y V) := by
  let c := Hybrid.query f o
  let F := fun u => flag (Response.target k c u = y)
  have he : (𝔼 V, flag (now t k f o y V)) = 𝔼 u, F u := by
    have hh := Response.integrate t k c ha (fun z _ => flag (z = y))
    simp only [Fintype.expect_const] at hh
    exact hh
  rw [he]
  refine Fintype.expect_equiv (Equiv.addLeft (Response.draw k c W)) _ _ fun u => ?_
  have hx : Response.draw k c (W + move a u) = Response.draw k c W + u :=
    mask_move _ _ c W a u hc
  change flag (Merge.frame t (Response.attach k _) c = y) = flag (Response.target k c _ = y)
  rw [←Response.target_eq t k c ha,hx]
  rfl

def pivot (c : Cipher) (r : Outcome) := ∃ a, covers r.1 a ∧ coeff c a = 1
end Circuit.Stopped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
