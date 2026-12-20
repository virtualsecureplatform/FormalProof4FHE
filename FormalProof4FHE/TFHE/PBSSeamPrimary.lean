module
public import FormalProof4FHE.TFHE.PBSSeamExpose
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Seam
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {n : ℕ} (bits : Fin (n+1) → Bool) (k : Secret) (t : Twiddles)
  (e : Fin (n+1) → Word) (r : RowWords)

theorem primary (a : ℕ) (ha : a < n+1) :
    ready (Chronology.trace bits k t e r []) a := by
  let v := Chronology.trace bits k t e r []
  let j : Fin (n+1) := ⟨a,ha⟩
  refine ⟨Space,inferInstance,inferInstance,fun _ _ => id,?_,fun _ => Rectangle.primary,
    fun _ => Narrow.input⟩
  intro R P hp
  let π := fun x => Equiv.addRight (Chronology.adjust j x)
  let Q (z) := v.ok R z a ∧ P z (v.get R z a)
  have he (x : Space) : (𝔼 z, flag (Q (π x z))) = 𝔼 z, flag (Q z) :=
    Fintype.expect_equiv (π x) _ _ fun _ => rfl
  have hh : (𝔼 z, 𝔼 x, flag (Q (π x z))) = 𝔼 z, flag (Q z) := by
    rw [Finset.expect_comm]
    simp only [he,Fintype.expect_const]
  change (𝔼 z, flag (Q z)) ≤
    (1/8) * ∑ _i : Cell, 𝔼 z, 𝔼 x, flag (v.ok R z a ∧ P z x)
  rw [←hh,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  refine le_trans ?_ (le_mul_of_one_le_left (Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => flag_nonneg _) (by norm_num))
  refine Finset.expect_le_expect fun z _ => ?_
  let f := fun x => flag (v.ok R z a ∧ P z x)
  refine le_trans ?_ (Fintype.expect_equiv (Equiv.addLeft (v.get R z a))
    (fun x => f (v.get R z a+x)) f (fun _ => rfl)).le
  refine Finset.expect_le_expect fun x _ => monoFlag ?_
  intro h
  have hx : v.get R (π x z) a = v.get R z a + x :=
    Chronology.vary bits k t e r R z j x
  refine ⟨trivial,?_⟩
  rw [←hx]
  exact hp _ _ _ (Chronology.unaffected bits k t e r R z j x) h.2
end Circuit.Seam
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
