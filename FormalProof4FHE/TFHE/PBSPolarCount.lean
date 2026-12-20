module
public import FormalProof4FHE.TFHE.PBSPolarFrame
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Polar
open Triple.Dormant
open Merge (Frame Key maskOf)
variable (t : Twiddles) (b : Fin 1 → Bool) (k : Key) (m : Inputs 1)
open scoped Classical

theorem subset {α : Type} [Fintype α] (P : α → Prop)
    {β : Type} [Fintype β] (f : α → β) (w : β → ℕ) {b : ℕ}
    (hb : ∀ k : ℕ, (Finset.univ.filter fun u => w u ≤ k ∧ k ≤ w u + 64).card ≤ b)
    (hi : ∀ u v, P u → P v → f u = f v → u = v)
    (hw : ∀ u v, P u → P v → w (f u) ≤ w (f v) + 64) :
    (𝔼 x, flag (P x)) ≤ b / Fintype.card α := by
  rw [Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [flag,Finset.sum_boole]
  apply Nat.cast_le.mpr
  let U := Finset.univ.filter P
  change U.card ≤ _
  by_cases h : U.Nonempty
  · obtain ⟨v,hv,hm⟩ := Finset.exists_max_image U (fun v => w (f v)) h
    have he (x) (hx : x ∈ U) : P x := (Finset.mem_filter.mp hx).2
    refine le_trans ?_ (hb (w (f v)))
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro x hx
      change f x ∈ (Finset.univ.filter fun u : β => w u ≤ w (f v) ∧
        w (f v) ≤ w u + 64)
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ (f x),hm x hx,hw v x (he v hv) (he x hx)⟩
    exact fun x hx y hy => hi x y (he x hx) (he y hy)
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]
  exact Nat.zero_le _

theorem count (z : Frame) :
    (𝔼 v, flag (view t b k m v = z)) ≤ Peak.peak / Fintype.card Vector :=
  subset _ (pack b k m) Peak.total Peak.interval
    (fun _ _ hx hy => inject t b k m (hx.trans hy.symm))
    (fun _ _ hx hy => close t b k m (hx.trans hy.symm))
end Circuit.Polar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
