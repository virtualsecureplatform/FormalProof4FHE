module
public import FormalProof4FHE.TFHE.PBSColumnLawTotal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ColumnLaw
open Double Triple.Dormant Transcript
variable {n : ℕ} (s : Setup stock) (x : Errors stock) (i : RoundIdx)
  (R : Log n Cell → Fin n → Cipher) (S : Finset RoundIdx)
  (U : Columns) (V : Draw n)

variable (P : Log n Cell → Prop) {δ : ℝ}

theorem compare (h : Prior R) (hδ : 0 ≤ δ) (hp : ∀ y, P y → covered s x (R y) y δ) :
    (𝔼 z, flag (P (Transcript.fresh R (observe s x) z))) ≤
      (𝔼 W, flag (P (rotation s x R W))) + 630*(4096^n * δ) := by
  have ht := total s x R Finset.univ P h hδ hp
  simp only [full,zero,Fintype.expect_const,Finset.card_univ,Fintype.card_fin] at ht
  rw [← Fintype.expect_equiv transpose
    (fun z => flag (P (Transcript.fresh R (observe s x) (transpose z)))) _ (fun _ => rfl)]
  rw [← Fintype.expect_equiv columns.symm
    (fun U => flag (P (rotation s x R (columns.symm U)))) _ (fun _ => rfl)]
  exact_mod_cast ht

theorem complement (p q : Prop) :
    1 ≤ flag (¬p ∧ q) + (flag p + flag (¬q)) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]

/-- Charge failure of the count test only on a comparison run.
Every error word, input and ring mask can remain fixed. -/
theorem upper (h : Prior R) (hδ : 0 ≤ δ) :
    (𝔼 W, flag (P (rotation s x R W))) ≤
      (𝔼 z, flag (P (Transcript.fresh R (observe s x) z))) +
      (𝔼 z, flag (¬ covered s x (R (Transcript.fresh R (observe s x) z))
        (Transcript.fresh R (observe s x) z) δ)) + 630*(4096^n * δ) := by
  let G := fun y => ¬P y ∧ covered s x (R y) y δ
  have hc := compare s x R G h hδ (fun _ hg => hg.2)
  have hl := Finset.expect_le_expect (s := Finset.univ) fun z _ =>
    complement (P (Transcript.fresh R (observe s x) z))
      (covered s x (R (Transcript.fresh R (observe s x) z)) (Transcript.fresh R (observe s x) z) δ)
  have hu := Finset.expect_le_expect (s := Finset.univ) fun W _ =>
    show flag (G (rotation s x R W)) + flag (P (rotation s x R W)) ≤ 1 by
      by_cases hp : P (rotation s x R W)
      · simp [G,hp]
      rw [flag_false hp,add_zero]
      unfold flag; split <;> norm_num
  simp only [Finset.expect_add_distrib,Fintype.expect_const] at hl hu
  unfold G at hc hu
  linarith only [hc,hl,hu]
end Circuit.ColumnLaw
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
