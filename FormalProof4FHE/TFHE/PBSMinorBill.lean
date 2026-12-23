module
public import FormalProof4FHE.TFHE.PBSMinorMobile
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Minor
open Double Triple.Dormant Fiber
set_option exponentiation.threshold 20000
open Mosaic (base around near)
variable (s : Setup stock) (r : RowWords) (R : RingTape)
variable (x y z w : Cipher) (W : SwitchMasks)

variable {f : SwitchMasks → Cipher × Cipher}
def stalled (p : Cipher × Cipher) := ¬free x y p ∧ difference x y p.1 p.2

def locked (p : Cipher × Cipher) (V : SwitchMasks) :=
  ¬difference x y p.1 p.2 ∧ meet s r R p V

theorem stalled_bound (hf : fixed x y f) :
    (𝔼 V, flag (stalled x y (f V) ∧ meet s r R (f V) V)) ≤
      1/2^6300 * 𝔼 V, flag (¬free x y (f V)) := by
  refine le_trans (condition hf _ _ shortVector (1/2^6300) ?_) ?_
  · rintro p ⟨_,d,hx,hy,h⟩
    exact ⟨d,hx,hy,fun V => moving s r R _ _ V h⟩
  exact mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun _ _ =>
    monoFlag fun h => h.1) (by positivity)

/-- A joint bound for two current signed queries chosen from earlier observations
of the *same* switch mask table. Only a small exact linear relation can escape
both permutation counts. -/
theorem bill (hf : fixed x y f) :
    (𝔼 V, flag (meet s r R (f V) V)) ≤
      1/2^6930 + 1/2^6300 * (𝔼 V, flag (¬free x y (f V))) +
        (𝔼 V, flag (locked s r R x y (f V) V)) := by
  refine le_trans ?_ (add_le_add (add_le_add (mobile_bound s r R x y hf)
    (stalled_bound s r R x y hf)) le_rfl)
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun V _ => ?_
  refine le_trans ?_ (add_le_add (flag_union (p := _ ∨ _) id) le_rfl)
  apply flag_union
  intro h
  by_cases hd : difference x y (f V).1 (f V).2
  · by_cases he : free x y (f V)
    · exact Or.inl (Or.inl ⟨he,h⟩)
    exact Or.inl (Or.inr ⟨⟨he,hd⟩,h⟩)
  exact Or.inr ⟨hd,h⟩
end Circuit.Minor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
