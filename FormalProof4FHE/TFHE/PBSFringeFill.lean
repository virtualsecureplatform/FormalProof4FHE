module
public import FormalProof4FHE.TFHE.PBSFringeAccept
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fringe
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Padded (Extra fill stable real past rejected decide_once)
variable {m : ℕ} {ρ : Type} [Fintype ρ]
variable {α : Fin m → Type} [∀ j, Fintype (α j)] [∀ j, Nonempty (α j)]
variable (v : Exposure.Trace ρ) (F : (j : Fin m) → Exposure.Cell → RingTape → α j → Space)
variable (j : Fin m)

/-- Complete only the counting trace after its guard has failed. The
extra cell is averaged out on that part of the count. -/
abbrev unused (i : Fin m) (_ : Exposure.Cell) (S : RingTape) (x : Exposure.Cell × α i) :=
  F i x.1 S x.2

omit [∀ j, Nonempty (α j)] in
theorem average {W : Type} [Fintype W] (B : W → Space → Prop) (S : RingTape) :
    (𝔼 w, 𝔼 u, flag (B w (unused F j 0 S u))) ≤
    (1/8) * ∑ i, 𝔼 w, 𝔼 u, flag (B w (F j i S u)) := by
  simp only [← Finset.univ_product_univ,Finset.expect_product,unused]
  rw [Finset.expect_comm,Fintype.expect_eq_sum_div_card,Fintype.card_fin,
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right (by norm_num) (Finset.sum_nonneg fun _ _ => ?_)
  exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => flag_nonneg _

set_option maxHeartbeats 600000 in
theorem all (h : Seam.offers v j (F j)) :
    Seam.offers (fill v (unused F)) j (F j) := by
  intro S Q hq
  have he := Padded.rejected v (unused F) j S Q hq
  have hh := average F j (fun w : Extra (fun i => Exposure.Cell × α i) × ρ =>
    fun y => ¬v.ok S w.2 j ∧ Q w y) S
  have ht := add_le_add (accepted v (unused F) j S Q (F j) h hq) (he.le.trans hh)
  simp only [←mul_add,←Finset.sum_add_distrib,←Finset.expect_add_distrib,←decide_once] at ht
  simpa only [show ∀ w, (fill v (unused F)).ok S w j = True from fun _ => rfl,true_and] using ht
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
