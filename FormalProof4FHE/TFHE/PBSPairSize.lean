module
public import FormalProof4FHE.TFHE.PBSPairLift
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pair
open Double Triple.Dormant Transcript
open scoped Classical
open Signed (Fingerprint marks)
open Pivot (Site)
open Sparse (Bits)
set_option exponentiation.threshold 18000

theorem square (A : Finset Bits) : (menu A).card^2 ≤ A.card * 6^2758 := by
  choose rep hr he using represent A
  let f : ↥(menu A) → A := fun z => ⟨bitRow (rep z),hr z⟩
  let g : ↥(menu A) → ↥(menu A) → Site → Fin 6 := fun x y => code (rep x) (rep y)
  have hc : Fintype.card (Site → Fin 6) = 6^2758 := by
    rw [Fintype.card_fun,Priority.sites,Fintype.card_fin]
  rw [←Fintype.card_coe,←Fintype.card_coe,←hc]
  refine codes f g fun x y u v h k hg => ?_
  have hf (i j : ↥(menu A)) (hj : f i = f j) : bitRow (rep i) = bitRow (rep j) := by
    change (f i).val = (f j).val
    rw [hj]
  obtain ⟨hx,hy⟩ := injective (rep x) (rep y) (rep u) (rep v)
    (hf _ _ h) (hf _ _ k) hg
  exact ⟨Subtype.ext ((he x).symm.trans (hx.trans (he u))),
    Subtype.ext ((he y).symm.trans (hy.trans (he v)))⟩

theorem size (A : Finset Bits) (m : ℕ) (h : A.card ≤ 2^m) {l : ℕ}
    (hl : m + 7130 ≤ 2*l) : (menu A).card ≤ 2^l := by
  rw [← Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0),←pow_mul,mul_comm l]
  refine (square A).trans ?_
  have hb : (6:ℕ)^2758 ≤ 2^7130 := by decide +kernel
  refine (Nat.mul_le_mul h hb).trans ?_
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) hl
end Circuit.Pair
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
