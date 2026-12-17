module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteMine

@[expose] public section
/-! Check the combined scalar and nonce error without independence or a successful search hypothesis. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteLimit
open InputIndexedOracle NativeTranscript
open WhirHonestEtaCompletion (risk)
open WhirHonestLayout (Layout standalone)
open WhirLogSelection (Case)
open WhirOodBinding (Auxiliary)
open WhirHonestPostRisk (commands profiles)
noncomputable section

def limit (l : Layout) (c : Case) (g : ℕ) :=
  commands c.fuel (WhirHonestEtaSelector.limit l c) g

theorem formula (l : Layout) (c : Case) (g : ℕ) :
    limit l c g = WhirHonestFourRoots.budget l + 106517 +
      (2*c.k + 20)*(c.fuel+3) + 4*(2^g * 267) := by
  unfold limit commands WhirHonestEtaSelector.limit WhirHonestEtaProgram.cost
    WhirHonestDrawCost.budget WhirHonestPostChain.budget WhirHonestPostStage.cost
    WhirHonestMining.cap
  simp only [show (2^16-1 : ℕ) = 65535 from rfl,
    show (2^14-1 : ℕ) = 16383 from rfl,show (2^13-1 : ℕ) = 8191 from rfl]
  ring

theorem smaller (l : Layout) (c : Case) (g : ℕ) :
    WhirHonestDrawRisk.limit c.fuel (WhirHonestFourRoots.budget l) c.k ≤ limit l c g := by
  unfold WhirHonestDrawRisk.limit WhirHonestDrawSelector.cost limit commands
    WhirHonestEtaSelector.limit WhirHonestEtaProgram.cost
  omega

theorem numeric {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout) (c : Case)
    (fuel : 9 ≤ c.fuel) (small : limit l c g ≤ 2^47) :
    risk aux l c ≤ 1 / 2^128 := by
  have h := WhirHonestCompletionPrice.numeric c.fuel 0 0 _ (limit l c g)
    (profiles aux).card fuel (by decide) (Nat.zero_le _) (smaller l c g) small
    (WhirHonestCompletionLimit.distinct aux)
  exact le_trans le_add_self h

theorem verifier (l : Layout) (c : Case) (g : ℕ) :
    WhirHonestCompleteResponse.budget c.fuel c.k ≤ limit l c g := by
  rw [formula,WhirHonestCompleteResponse.formula]
  omega

theorem range (c : Case) (g : ℕ) (bits : g = 17 ∨ g = 18)
    (fuel : c.fuel ≤ 64) (dim : c.k ≤ 2^32) : limit standalone c g ≤ 2^45 := by
  rw [formula,WhirHonestFourRoots.standalone]
  have h := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 dim) 20)
    (Nat.add_le_add_right fuel 3)
  rcases bits with rfl|rfl <;> omega

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteLimit
