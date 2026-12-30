module
public import FormalProof4FHE.HasteBoots.HayateSwitchRaw
public import FormalProof4FHE.HasteBoots.HayateSwitchScript

@[expose] public section
/-! Coefficient order in the recursive verifier. The residual target is first,
followed by sample answers in request order and distinct queried positions
in increasing order. Sampling points uses contiguous row-major slices. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace PublicCoin

open HayateTape HayateFiatShamir WhirNoPowQueries HayateGoldSix
open NativeAtomicIndexLaw NativeIndexRequest

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

variable {t m : ℕ} {I : Type} [LinearOrder I]

def pointLayout (t m : ℕ) : (Fin (t*m) → K) ≃ Tape m t K :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)

theorem pointLayout_at (v : Fin (t*m) → K) (i : Fin t) (j : Fin m) :
    pointLayout t m v i j = v (finProdFinEquiv (i,j)) := rfl

theorem point_offset (i : Fin t) (j : Fin m) :
    (finProdFinEquiv (i,j)).val = i.val*m + j.val := by
  simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

def positions (t : ℕ) (S : Finset I) : Fin (t + S.card + 1) ≃ Terms t S :=
  (finSuccEquiv _).trans (Equiv.optionCongr (finSumFinEquiv.symm.trans
    (Equiv.sumCongr (Equiv.refl _) (S.orderIsoOfFin rfl).toEquiv)))

def coeffLayout (t : ℕ) (S : Finset I) :
    (Fin (t + S.card + 1) → K) ≃ (Terms t S → K) :=
  Equiv.arrowCongr (positions t S) (Equiv.refl _)


variable (S : Finset I) (v : Fin (t + S.card + 1) → K)

theorem target_first : coeffLayout t S v none = v 0 := by
  rw [show (none : Terms t S) = positions t S 0 by simp [positions]]
  simp [coeffLayout]

theorem sample_offset (j : Fin t) :
    coeffLayout t S v (some (.inl j)) = v (Fin.castAdd S.card j).succ := by
  have eq : positions t S (Fin.castAdd S.card j).succ = some (.inl j) := by
    rw [← finSumFinEquiv_apply_left]
    simp [positions,Equiv.optionCongr,-finSumFinEquiv_apply_left,-finSumFinEquiv_apply_right]
  rw [← eq]
  simp [coeffLayout]

theorem queried_offset (j : Fin S.card) :
    coeffLayout t S v (some (.inr (S.orderIsoOfFin rfl j))) = v (Fin.natAdd t j).succ := by
  have eq : positions t S (Fin.natAdd t j).succ = some (.inr (S.orderIsoOfFin rfl j)) := by
    rw [← finSumFinEquiv_apply_right]
    simp [positions,Equiv.optionCongr,-finSumFinEquiv_apply_left,-finSumFinEquiv_apply_right]
  rw [← eq]
  simp [coeffLayout]

theorem queried_order (j : Fin S.card) :
    (S.orderIsoOfFin rfl j).val = (S.sort (· ≤ ·))[j.val]'(by simp) :=
  orderEmbOfFin_apply S rfl j

def single : (Fin 1 → K) ≃ K :=
  ⟨fun x => x 0,fun y _ => y,fun x => by funext i; rw [Subsingleton.elim i 0],fun _ => rfl⟩

end PublicCoin

end
end FormalProof4FHE.HasteBoots.HayateSwitch
