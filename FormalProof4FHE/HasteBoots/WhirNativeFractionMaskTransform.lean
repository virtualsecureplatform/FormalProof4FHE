module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionOpeningPrice

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMaskTransform
open NativeFields (Goldilocks)
open WhirGoldFour (K basis)
open WhirPulled (lift)
open WhirOtp (Memory pad)
open WhirCosetEvaluation (value)
open WhirOpeningRows (lanes)
open WhirClaimWords (word)
noncomputable section

/-- The four strided base vectors used by the online mask transform. -/
def strided (m : Memory) (l : Fin 4) (i : ℕ) := m (4*i+l.val)

/-- Projecting after evaluation and transforming each lane separately agree
at every base-field point, including all bit-reversed coset coordinates. -/
theorem project (d : ℕ) (m : Memory) (z : Goldilocks) (l : Fin 4) :
    basis.equivFun (value d (fun i => pad m (4*i)) (lift z)) l =
      value d (strided m l) z := by
  unfold value WhirSharedSumcheck.dot
  rw [map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← WhirHonestNativeSymbols.weights,mul_comm]
  change basis.equivFun (algebraMap Goldilocks K _ * pad m (4*i)) l = _
  rw [← Algebra.smul_def,map_smul,Pi.smul_apply,smul_eq_mul,pad,
    LinearEquiv.apply_symm_apply,mul_comm]
  rfl

theorem masked (omega : K) (m : Memory) (i : ℕ) (l j : Fin 4) :
    lanes (WhirHonestSource.mask omega (fun k => pad m (4*k))) i l j =
    word (basis.equivFun (value 15 (fun k => pad m (4*k))
      (WhirHonestSource.point omega (WhirHonestSource.index i) j)) l) false := by
  have col : (⟨(l.val*4+j.val)%4,by omega⟩ : Fin 4) = j := Fin.ext (by dsimp; omega)
  have row : (⟨(l.val*4+j.val)/4,by omega⟩ : Fin 4) = l := Fin.ext (by dsimp; omega)
  simp only [lanes,WhirHonestSource.mask,WhirClaimWords.encode,col,row]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMaskTransform
