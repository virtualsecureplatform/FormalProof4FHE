module
public import FormalProof4FHE.TFHE.PBSHarmonicAffine
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Harmonic
open Triple.Dormant Transcript
variable {n : ℕ}
open scoped Classical

def piece (P : Z → Prop) (k v : Z) :=
  𝔼 a, chi (k*(v-a)) * (flag (P a) : ℂ)

def box (P : Fin n → Z → Prop) (v : Tuple n) : ℂ :=
  flag (∀ j, P j (v j))

def mode (P : Fin n → Z → Prop) (k v : Tuple n) :=
  ∏ i, piece (P i) (k i) (v i)

theorem factor (P : Fin n → Z → Prop) (y : Tuple n) :
    box P y = ∏ j, (flag (P j (y j)) : ℂ) := by
  unfold box
  by_cases h : ∀ j, P j (y j)
  · simp [h]
  rw [flag_false h,Complex.ofReal_zero]
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [flag_false hi,Complex.ofReal_zero])).symm

theorem character (k v : Tuple n) :
    chi (dot k v) = ∏ j, chi (k j * v j) := by
  unfold dot
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction with
  | empty => simp [zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,add,ih]

theorem product (P : Fin n → Z → Prop) (k v : Tuple n) :
    chi (dot k v) * transform (box P) k = mode P k v := by
  rw [response]
  simp only [character,factor,Pi.sub_apply,← Finset.prod_mul_distrib,mode,piece,
    Fintype.expect_eq_sum_div_card,Finset.prod_div_distrib,
    Fintype.prod_sum,Finset.prod_const,Finset.card_univ,Fintype.card_fun,Nat.cast_pow]
end Circuit.Harmonic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
