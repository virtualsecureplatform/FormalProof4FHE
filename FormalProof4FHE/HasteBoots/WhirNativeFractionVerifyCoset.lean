module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyTerminal

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyCoset
open WhirMainInner (generator)
open WhirNativeFractionSubdomain (reduce)
open WhirCosetEvaluation (siblings domain gen index inverses point)
open WhirCosetFold (even pair)
open ConcreteNTTBitReverse (word)
open WhirProofRounds (Final compareAt values target)
open WhirMultiProof (extValue)
open NativeNTTRoots (goldilocksTop)
open NativeFields (Goldilocks)
open WhirGoldFour (K)
noncomputable section

theorem reciprocalRoot : (8554224884056360729 : Goldilocks) = goldilocksTop⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  decide +kernel

variable {b k d : ℕ}
theorem tower (width : b+k ≤ 32) (le : d ≤ k) :
    gen (generator (b+k)) k d = generator (b+d) := by
  unfold gen
  have eq : b+d+(k-d) = b+k := by omega
  have h := reduce (b := b+d) (k := k-d) (by omega)
  rw [eq] at h
  exact h

theorem inverse (width : b+k ≤ 32) (lt : d < k) (i : Fin (2^b)) (j : Fin (2^d)) :
    inverses (generator (b+k)) k i d j =
      (generator (b+(d+1)) ^ word (b+(d+1)) (i.val*2^(d+1)+2*j.val))⁻¹ := by
  have h := (siblings (w := generator (b+k)) lt (by omega)
    (WhirMainInner.half _ (by omega) width) i j).2.2.2
  rw [h,point,tower width lt,index,even]

theorem last (p : Final) (alpha : Fin 1 → K) (js : List ℕ) (i : Fin (2^13)) :
    compareAt p (generator 14) alpha js i ↔
      pair (generator 14 ^ word 14 (i.val*2))⁻¹
        (extValue (values p.opening js i.val 0)) (extValue (values p.opening js i.val 1)) (alpha 0) =
        WhirCosetEvaluation.powEval 6 (target p) (generator 13 ^ word 13 i.val) := by
  have inv := inverse (b := 13) (k := 1) (d := 0) (by decide) (by decide) i 0
  have root := reduce (b := 13) (k := 1) (by decide)
  unfold compareAt
  rw [root,WhirCosetFold.fold,WhirCosetFold.fold,WhirCosetFold.layer,inv]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyCoset
