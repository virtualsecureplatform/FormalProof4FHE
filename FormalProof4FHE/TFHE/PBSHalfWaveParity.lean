module
public import FormalProof4FHE.TFHE.PBSChordDense
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.HalfWave
open Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical

def half : Z := 32768

theorem double : half+half = 0 := by decide +kernel
theorem nonzero : half ≠ 0 := by decide +kernel

theorem order_two (a : Z) : a+a = 0 ↔ a = 0 ∨ a = half := by
  simp only [Fin.ext_iff,Fin.val_add,Fin.val_zero,
    show half.val = 32768 from rfl]
  omega

theorem amplitude : chi half = -1 := by
  have h : (chi half-1)*(chi half+1) = 0 := by
    rw [show ∀ z : ℂ, (z-1)*(z+1) = z*z-1 by intro z;ring,
      ←Harmonic.add,double,Harmonic.zero,sub_self]
  have hn : chi half - 1 ≠ 0 := sub_ne_zero.mpr (mt (primitive _).mp nonzero)
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left hn)

theorem chord : ‖chi half-1‖ = 2 := by
  rw [amplitude,show (-1:ℂ)-1 = -2 by ring,norm_neg]
  norm_num

theorem factor : Chord.factor half = 1/32 := by
  rw [Chord.factor,ite_eq_right nonzero,chord]
  norm_num

theorem rate : Harmonic.rate half = 1/16 := by
  rw [Harmonic.rate,ite_eq_right nonzero,chord]
  norm_num

def all (n : ℕ) : Tuple n := fun _ => half

theorem full : Chord.product (all n) = 1/32^n ∧ Harmonic.cost (all n) = 1/16^n := by
  simp only [all,Chord.product,Harmonic.cost,factor,rate,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    div_pow,one_pow]
  exact ⟨trivial,trivial⟩
end Circuit.HalfWave
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
