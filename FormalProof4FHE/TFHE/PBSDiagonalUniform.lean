module
public import FormalProof4FHE.TFHE.PBSDiagonalCount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Diagonal
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
theorem by_card {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (p : α → β → Prop) (k : ℕ) (hc : Fintype.card α * 2^k ≤ Fintype.card β)
    (h : ∀ i x y, p i x → p i y → x = y) :
    (𝔼 z, flag (∃ i, p i z)) ≤ 1/2^k := by
  refine (Four.sum_bound p (fun i => Five.unique_bound _ (h i))).trans ?_
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hc

theorem uniform (loop : Bool) (y : Space) (m : Marks) :
    (𝔼 z, flag (possible loop y m z)) ≤ 1/2^2628 := by
  refine by_card (hasTicket loop y m) 2628 card ?_
  rintro t _ _ ⟨a,e,ha,ha',rfl⟩ ⟨b,f,hb,hb',rfl⟩
  exact read (ha.trans hb.symm) (ha'.trans hb'.symm)

set_option exponentiation.threshold 8192

variable {α : Type} [Fintype α] (F : RingTape → α → Space)

theorem point (loop : Bool) (hf : Light F) (w : Finset Op)
    (g : RingTape → ℕ → Space) (b : ℕ) {h : ℕ} (hc : w.card+2*h ≤ 2612) :
    (𝔼 R, 𝔼 u, flag (mark loop (F R u) (g R b) ∈ Grouped.targets w (g R))) ≤ 1/2^h := by
  let P := fun R u => mark loop (F R u) (g R b) ∈ Grouped.targets w (g R)
  let Q := fun R x => ∃ m : ↥(Grouped.targets w (g R)), possible loop (g R b) m.val x
  have he (R u) (hp : P R u) (d) : Q R (F R u + widen d) :=
    ⟨⟨_,hp⟩,_,F R u,d,rfl,rfl,rfl⟩
  have hu (R) : (𝔼 x, flag (Q R x)) ≤ 2^w.card * (1/2^2628) := by
    refine (Four.sum_bound (fun m : ↥(Grouped.targets w (g R)) =>
      possible loop (g R b) m.val) (fun _ => uniform _ _ _)).trans ?_
    rw [Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right (Grouped.size _ _) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  refine (transfer_sq F P Q he hu).trans ?_
  refine (mul_le_mul hf le_rfl (by positivity) (by positivity)).trans ?_
  rw [←mul_assoc,←pow_add,mul_one_div,div_pow,one_pow,←pow_mul,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)
end Circuit.Diagonal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
