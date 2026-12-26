module
public import FormalProof4FHE.TFHE.PBSStrataBands
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Strata
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Diagonal (mark shape)
open Grouped (targets)
variable {ρ α : Type} [Fintype ρ] [Nonempty ρ] [Fintype α]
  (v : Exposure.Trace ρ) (a b : ℕ) (F : RingTape → α → Space)
  (s w : Finset Op)
set_option exponentiation.threshold 8192

theorem point (loop : Bool) (hf : Narrow.Quality F) (w : Finset Op)
    (g : RingTape → ℕ → Space) (b : ℕ) {h : ℕ} (hc : w.card+2*h ≤ 2624) :
    (𝔼 R, 𝔼 u, flag (mark loop (F R u) (g R b) ∈ Grouped.targets w (g R))) ≤ 1/2^h := by
  let P := fun R u => mark loop (F R u) (g R b) ∈ Grouped.targets w (g R)
  let Q := fun R x => ∃ m : ↥(Grouped.targets w (g R)), Diagonal.possible loop (g R b) m.val x
  have he (R u) (hp : P R u) (d) : Q R (F R u + widen d) :=
    ⟨⟨_,hp⟩,_,F R u,d,rfl,rfl,rfl⟩
  have hu (R) : (𝔼 x, flag (Q R x)) ≤ 2^w.card * (1/2^2628) := by
    refine (Four.sum_bound (fun m : ↥(Grouped.targets w (g R)) =>
      Diagonal.possible loop (g R b) m.val) (fun _ => Diagonal.uniform _ _ _)).trans ?_
    rw [Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right (Grouped.size _ _) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  refine (transfer_sq F P Q he hu).trans ?_
  refine (mul_le_mul hf.light le_rfl (by positivity) (by positivity)).trans ?_
  rw [←mul_assoc,←pow_add,mul_one_div,div_pow,one_pow,←pow_mul,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem neighbor (hf : Narrow.Quality F) {h : ℕ} (hc : w.card+2*h ≤ 2624)
    (hb : witnessAt s a b) (hn : ∀ e ∈ s.erase (a,b), e = (a,a)) :
    (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧
      applied s a (v.get R z) (F R u) ∈ targets w (v.get R z))) ≤ 1/2^h := by
  obtain ⟨loop,he⟩ := shape a b s hb hn
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun z _ => le_trans ?_
    (point F loop hf w (fun R => v.get R z) b hc)
  simp only [he]
  exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => monoFlag And.right
end Circuit.Strata
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
