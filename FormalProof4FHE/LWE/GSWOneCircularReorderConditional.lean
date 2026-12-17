import FormalProof4FHE.LWE.GSWOneCircularReorderCross

/-! # A conditional mean square bound with arbitrary exterior rows -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

variable {q n d : ℕ} [NeZero q] (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p) (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Wide" => BatchTranscript (ZMod q) n (M+M)
local notation "Input" => BatchTranscript (ZMod q) d (M+M)
local notation "cut" => splitEquiv (ZMod q) n M M

local notation "Half" => BatchTranscript (ZMod q) d M


def onHalf (z : Raw) (x : Half) := shifted g p D z (pad e x)

omit [NeZero q] in
theorem cut_pad (x : Input) :
    cut (pad e x) =
      (pad e ((splitEquiv (ZMod q) d M M x).1),pad e ((splitEquiv (ZMod q) d M M x).2)) := by
  apply Prod.ext <;> apply Prod.ext
  · ext i j
    change Sum.elim x.1 (0 : Masks q (n-d) (M+M)) (e.symm i) (Fin.castAdd M j) =
      Sum.elim (fun a t ↦ x.1 a (Fin.castAdd M t)) (0 : Masks q (n-d) M) (e.symm i) j
    cases e.symm i <;> rfl
  · rfl
  · ext i j
    change Sum.elim x.1 (0 : Masks q (n-d) (M+M)) (e.symm i) (Fin.natAdd M j) =
      Sum.elim (fun a t ↦ x.1 a (Fin.natAdd M t)) (0 : Masks q (n-d) M) (e.symm i) j
    cases e.symm i <;> rfl
  · rfl

omit [NeZero q] in
theorem test_eq (a b : Raw) :
    test g p D e (a,b) = Twin.run (both (onHalf g p D e a) (onHalf g p D e b)) := by
  funext x
  unfold test
  rw [cut_pad]
  rfl

omit [NeZero q] in
theorem pad_sum {m : ℕ} (x y : BatchTranscript (ZMod q) d m) :
    pad e (x+y) = pad e x + pad e y := by
  refine Prod.ext ?_ rfl
  ext i j
  change Sum.elim (x.1+y.1) (0 : Masks q (n-d) m) (e.symm i) j =
    Sum.elim x.1 (0 : Masks q (n-d) m) (e.symm i) j +
    Sum.elim y.1 (0 : Masks q (n-d) m) (e.symm i) j
  cases e.symm i
  · rfl
  · exact (zero_add _).symm

theorem uniform_shift (a : Raw) (t : Half) :
    score ($ᵗ Half) (onHalf g p D e (pad e t + a)) = score ($ᵗ Half) (onHalf g p D e a) := by
  let E := Equiv.addRight t
  have he : onHalf g p D e (pad e t + a) = onHalf g p D e a ∘ E := by
    funext x
    simp only [onHalf,shifted,Function.comp_apply,E,Equiv.coe_addRight,pad_sum,add_assoc]
  rw [he,score,score]
  exact congrArg ENNReal.toReal (probOutput_congr rfl
    (evalDist_bind_bijective_uniform_cross E E.bijective (onHalf g p D e a)))

variable (χ : ProbComp (ZMod q))

noncomputable def sensitivity (a : Raw) (t : Half) (s : Bits d) :=
  score (Twin.fixed χ M s) (onHalf g p D e (pad e t + a)) -
    score (Twin.fixed χ M s) (onHalf g p D e a)

theorem second (a : Raw) (t : Half) (b : ℝ)
    (h : ∀ z, LearningWithErrors.realAdvantage (binary d (M+M) χ) (test g p D e z) ≤ b) :
    (𝔼 s, (sensitivity g p D e χ a t s)^2) ≤ 4*b := by
  have hh (l r : Raw) := h (l,r)
  simp only [test_eq,advantage_eq_boolDistAdvantage] at hh
  exact contrast_bound χ _ _ (uniform_shift g p D e a t) b (hh _ _) (hh _ _) (hh _ _)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
