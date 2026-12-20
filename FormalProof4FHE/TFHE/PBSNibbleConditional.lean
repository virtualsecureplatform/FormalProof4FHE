module
public import FormalProof4FHE.TFHE.PBSNibblePerm
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Nibble
open Triple.Dormant
open Merge (Frame)
open Response (Fixed attach)
open Hybrid (Registers)
variable (t : Twiddles) (k : Response.Fixed)
variable (f : Registers) (os : List Op) (o : Op) (W : SwitchMasks)
variable (C : Cells) (J : Sites) (D : Directions) (L : HistoryLog) (u : Draw)

theorem act (b : Book) (n : ℕ) (h : exposed J b n o) :
    let x := Hybrid.query b.regs o
    seen k x (revise k J b n o u W) =
      vary (fun i => coeff x (pick J b n o i)) (seen k x W) (old k J b.log W) u := by
  intro x
  rw [revise,ite_eq_left h]
  exact funext fun i => add k x W _ _ i

theorem locally (b : Book) (n : ℕ) (F : Vector → ℝ) :
    (𝔼 w, flag (exposed J b n o) *
      F (seen k (Hybrid.query b.regs o) (revise k J b n o w W))) =
        flag (exposed J b n o) * 𝔼 v, F v := by
  by_cases h : exposed J b n o
  · rw [←Finset.mul_expect]
    simp only [act k o W J _ b n h]
    rw [uniform _ (picked o J b n h).2.2.2]
  simp only [flag_false h,zero_mul,Fintype.expect_const]

theorem average {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (e : β → Equiv.Perm α) (F : α → ℝ) :
    (𝔼 x, F x) = 𝔼 x, 𝔼 v, F (e v x) := by
  have he (v : β) : (𝔼 x, F (e v x)) = 𝔼 x, F x :=
    Fintype.expect_equiv (e v) _ F (fun _ => rfl)
  rw [Finset.expect_comm]
  simp only [he,Fintype.expect_const]

/-- The mask at the current gate is exactly uniform in this count,
even after fixing the entire replayed history and the witnesses chosen
from it. No condition on the distribution of earlier ciphertexts is used. -/
theorem conditional (hc : respects C J) (F : Book → Vector → ℝ) :
    (𝔼 V, let b := replay t k f C os V; flag (exposed J b os.length o) * F b (seen k (Hybrid.query b.regs o) V)) =
      𝔼 V, let b := replay t k f C os V;  flag (exposed J b os.length o) * 𝔼 v, F b v := by
  rw [average (perm t k f os o C J hc)]
  refine Finset.expect_congr rfl fun V _ => ?_
  simp only [perm,Equiv.ofBijective_apply,unchanged_log t k f os o V C J _ hc]
  exact locally k o V J _ _ _
end Circuit.Nibble
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
