module
public import FormalProof4FHE.HasteBoots.HayateDesignGold

@[expose] public section
/-! Check the sampling inequalities for each committed stage separately. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module
open scoped Classical
noncomputable section



open HayateOrbit.Profile WhirParameters

set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2048

def sampling (s : Stage) :=
  let L := s.w
  let M := s.N - s.A + 1
  let pairs := L.choose 2 * ∑ j ∈ range (s.folds+1), q^j
  let triples := (q*L).choose 3 * ∑ j ∈ range s.folds, q^j
  let limit := M.choose 2
  (pairs * limit + triples) * s.K.log2^s.samples * 2^268 ≤ limit * q^s.samples

theorem all_samples : ∀ i : Fin 6, let s := stage i
    2^s.K.log2 = s.K ∧ s.t ≤ s.A ∧ s.A < s.N ∧
    (s.w+1)^2 ≤ goldilocksPrime ∧ s.N - s.A + 3 ≤ q ∧ sampling s := by
  unfold sampling
  simp only [chooseThree, Nat.choose_two_right]
  decide +kernel

end
end FormalProof4FHE.HasteBoots.HayateDesign
