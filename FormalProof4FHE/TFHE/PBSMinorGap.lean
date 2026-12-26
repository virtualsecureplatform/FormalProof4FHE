module
public import FormalProof4FHE.TFHE.PBSMinorCondition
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

def meet (p : Cipher × Cipher) (V : SwitchMasks) :=
  Transport.angles (readout s r R p.1 V) = Transport.angles (readout s r R p.2 V)

theorem distance {a b : Vector} (h : Transport.angles a = Transport.angles b) (i : RoundIdx) :
    near 31 (a i - b i) := by
  have he := congrArg Fin.val (congrFun h i)
  simp only [Transport.angles] at he
  refine ⟨((a i).val:ℤ) - (b i).val,?_,?_⟩
  · rw [abs_le]
    omega
  simp only [Int.cast_sub,Int.cast_natCast,Fin.cast_val_eq_self]

theorem separated (a : Z) (i j : Fin 1024)
    (hi : near 31 (a + 64*(i.val:Z))) (hj : near 31 (a + 64*(j.val:Z))) : i = j := by
  obtain ⟨e,he,hi⟩ := hi
  obtain ⟨f,hf,hj⟩ := hj
  have h₀ := congrArg Fin.val hi
  have h₁ := congrArg Fin.val hj
  rw [Fin.val_add,Fin.val_mul,Fin.val_natCast,Fin.val_intCast] at h₀ h₁
  rw [show (64:Z).val = 64 from rfl] at h₀ h₁
  rw [abs_le] at he hf
  apply Fin.ext
  omega

def shortVector (u : Coincide.Short) : Vector := fun i => (u i).val

theorem moving {d : Direction} (hd : coeff z d - coeff w d = 64) :
    (𝔼 u, flag (meet s r R (z,w) (W + move d (shortVector u)))) ≤ 1/2^6300 := by
  have hh (u : Coincide.Short) (h : meet s r R (z,w) (W + move d (shortVector u))) (i) :
      near 31 (readout s r R z W i - readout s r R w W i + 64*((u i).val:Z)) := by
    have he := distance h i
    rw [readout_add,readout_add,add_sub_add_comm,←sub_mul,hd] at he
    exact he
  refine (Five.unique_bound _ (fun u v hu hv => funext fun i =>
    separated _ _ _ (hh u hu i) (hh v hv i))).trans ?_
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,show stock.n = 630 by rfl]
  norm_num
end Circuit.Minor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
