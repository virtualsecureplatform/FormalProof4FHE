module
public import FormalProof4FHE.TFHE.PBSPhaseSumBlocks
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.PhaseSum
open Double Triple.Dormant
open scoped Classical
variable {X S Y B A : Type} [Fintype X] [Fintype S] [Fintype B] [Fintype A] [AddCommGroup A]

variable (sample : S → X → Y) (state : Y → S) (label : Y → B)
variable (w : Y → A) (L : List (Y → A)) (F : S → A → ℝ)
variable (v : B → A) (r : ℕ) (z : A)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def parallel (u : ι → B) (i : ι) := v (u i)

omit [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] in
theorem at_site (t : Fin r → ι → B) (i : ι) :
    displacement (parallel v) r t i = displacement v r (fun j => t j i) := by
  simp only [displacement,Finset.sum_apply,parallel]

def preimage (u : A) := Finset.univ.filter fun t => displacement v r t = u

omit [Fintype A] in
theorem read {t : Fin r → B} {u : A} (h : t ∈ preimage v r u) : displacement v r t = u :=
  (Finset.mem_filter.mp h).2

omit [Fintype A] in
theorem product (D : ℕ) (hd : fibres v r D) :
    fibres (parallel (ι:=ι) v) r (D^Fintype.card ι) := by
  intro z
  let T := preimage (parallel v) r z
  let F := fun i => preimage v r (z i)
  let f : ↥T → ∀ i, ↥(F i) := fun t i =>
    ⟨fun j => t.val j i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (at_site v r t.val i).symm.trans (congrFun (read _ _ t.property) i)⟩⟩
  have hi : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    funext j i
    exact congrFun (congrArg Subtype.val (congrFun he i)) j
  change T.card ≤ _
  rw [←Fintype.card_coe]
  refine (Fintype.card_le_of_injective f hi).trans ?_
  rw [Fintype.card_pi]
  refine (Finset.prod_le_prod (g := fun _ => D) fun i _ => ?_).trans_eq ?_
  · rw [Fintype.card_coe]
    exact hd (z i)
  rw [Finset.prod_const,Finset.card_univ]
end Circuit.PhaseSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
