module
public import FormalProof4FHE.TFHE.PBSAngleCountShift
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.AngleCount
open Triple.Dormant Double Fiber
/-- Averaging over permutations permits a different upper bound at
each base point. No invariance of the event is required. -/
theorem comparison {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (f g : α → ℝ) (e : β → Equiv.Perm α) (h : ∀ x, (𝔼 y, f (e y x)) ≤ g x) :
    (𝔼 x, f x) ≤ 𝔼 x, g x := by
  have he (y : β) : (𝔼 x, f (e y x)) = 𝔼 x, f x := Fintype.expect_equiv (e y) _ f (fun _ => rfl)
  have ha := Finset.expect_le_expect (s := Finset.univ) (fun x _ => h x)
  rw [Finset.expect_comm] at ha
  simpa only [he,Fintype.expect_const] using ha

variable (s : Setup stock) (t : Twiddles) (r : RowWords)
    (i : Fin 2048) (q : Trial) (R : RingTape) (k : RoundIdx) (u : Vector)
local notation "p" => (fun v => refTrial s t r v i)
local notation "P" => (p u)

/-- With any earlier accumulator test, agreement costs a factor of
2048, excluding the periodic states charged separately. -/
theorem thin (A : Stored → Prop) :
    (𝔼 u, flag (A ((p u).state R k.val) ∧ matchAt s t r i q R k u)) ≤
      (𝔼 u, flag (A ((p u).state R k.val))) / 2048 := by
  rw [Finset.expect_div]
  apply comparison _ _ (vary k)
  intro u
  simp only [invariant]
  by_cases h : A ((p u).state R k.val)
  · simp only [h,true_and,flag_true trivial]
    simpa only [Fintype.card_fin,Nat.cast_ofNat] using
      Five.unique_bound _ (unique s t r i q R k u)
  simp only [h,false_and,flag_false not_false,Fintype.expect_const,zero_div,le_refl]

end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
