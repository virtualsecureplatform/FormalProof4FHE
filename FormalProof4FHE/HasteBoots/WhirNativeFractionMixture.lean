module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceStage

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMixture
open NativeFields (Goldilocks)
open WhirGoldFour (K)
open WhirHonestSource (Rows lifted)
open WhirHonestInitial (mixed sources)
open WhirInstanceFrame (weighted snoc)
noncomputable section

variable (a : Rows) (m : ℕ → K) (eta : K)

theorem linear (i : ℕ) :
    mixed a m eta i =
      eta^4 * m i + (((lifted (a 0) i + eta * lifted (a 1) i) +
        (eta * eta) * lifted (a 2) i) + (eta * eta * eta) * lifted (a 3) i) := by
  let f := fun j => lifted (a j) i
  have h : (fun r => sources a m r i) = Fin.snoc f (m i) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [sources,Fin.snoc_last]
    · simp only [sources,Fin.snoc_castSucc,f]
  rw [mixed,h,snoc,weighted,one_mul,add_comm]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMixture
