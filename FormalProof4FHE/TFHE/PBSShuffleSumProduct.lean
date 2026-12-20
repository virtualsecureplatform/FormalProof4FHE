module
public import FormalProof4FHE.TFHE.PBSShuffleSumBound
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ShuffleSum
open Double Triple.Dormant Transcript
open scoped Classical
variable {B A : Type} [Fintype B] [AddCommGroup A]
variable {r : ℕ} (V : Fin r → B → A) (f : A → ℝ) (D : ℝ)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
open PhaseSum (parallel)

def preimage (u : A) := Finset.univ.filter fun t => disp V t = u

theorem read {t : Fin r → B} {u : A} (h : t ∈ preimage V u) :
    disp V t = u := (Finset.mem_filter.mp h).2

omit [Fintype B] [Fintype ι] [DecidableEq ι] in
theorem at_site (t : Fin r → ι → B) (i : ι) :
    disp (fun j => parallel (V j)) t i = disp V (fun j => t j i) := by
  simp only [disp,Finset.sum_apply,parallel]

theorem product {M : ℕ} (hm : fibres V M) :
    fibres (fun j => parallel (ι:=ι) (V j)) (M^Fintype.card ι) := by
  intro z
  let T := preimage (fun j => parallel (V j)) z
  let F := fun i => preimage V (z i)
  let f : ↥T → ∀ i, ↥(F i) := fun t i =>
    ⟨fun j => t.val j i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (at_site V t.val i).symm.trans (congrFun (read _ t.property) i)⟩⟩
  have hi : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    funext j i
    exact congrFun (congrArg Subtype.val (congrFun he i)) j
  change T.card ≤ _
  rw [←Fintype.card_coe]
  refine (Fintype.card_le_of_injective f hi).trans ?_
  rw [Fintype.card_pi]
  refine (Finset.prod_le_prod (g := fun _ => M) fun i _ => ?_).trans_eq ?_
  · rw [Fintype.card_coe]
    exact hm (z i)
  rw [Finset.prod_const,Finset.card_univ]
end Circuit.ShuffleSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
