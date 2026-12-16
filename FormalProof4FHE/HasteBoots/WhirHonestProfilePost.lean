module
public import FormalProof4FHE.HasteBoots.WhirHonestProfileSearch

public import FormalProof4FHE.HasteBoots.WhirHonestPostRisk

@[expose] public section
/-! Cover every continuation profile with one scalar exhaustion event. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestProfilePost
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirSharedMachine (shared history)
open WhirOodBinding (Auxiliary)
open WhirHonestChain (Setup)
open WhirHonestFailure (Rejected)
open WhirHonestPostReplay (Small Clear generated)
open WhirHonestPostChain (budget program bounded)
open WhirHonestStageHistory (bad)
open WhirHonestScalarLoss (loss)
open WhirHonestMining (Good)
open WhirForkExecution (Check next)
open WhirGroundQueries (answer)
open OracleProgram (run)
open scoped Classical
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g)

open WhirHonestPostRisk (Success nonce schedule commands covered)

def risk (fuel limit : ℕ) := (limit : ENNReal) * loss fuel + 15 / 2^133

variable {M A : Type} (step : M → OracleMachine.Command M A) (start : M)
    (fuel limit : ℕ)

theorem outside (grind : g = 17 ∨ g = 18) :
    ∃ exc : Set World, law exc ≤ risk fuel limit ∧
      ∀ w ∉ exc, ∀ c : Setup, c.fuel = fuel →
        Clear aux c w (history step limit start w).2 ∧ Good g 267 w := by
  let failed : Set World := {w | ∃ pr, w ∈ bad step start pr fuel limit}
  have size : law failed ≤ (limit : ENNReal) * loss fuel :=
    WhirHonestProfileSearch.search step start fuel limit
  refine ⟨failed ∪ WhirPowRetries.any_seed g (WhirHonestMining.cap g 267),(measure_union_le _ _).trans
    (add_le_add size (nonce grind)),?_⟩
  intro w ok c eq
  have safe (pr) :
      WhirHonestCovered.Enough w (history step limit start w).2 pr c.fuel := by
    rw [eq]
    intro tag pre hit out
    exact ok (.inl (⟨pr,tag,pre,hit,out⟩))
  refine ⟨⟨safe _,safe _,
    safe _,safe _⟩,?_⟩
  intro h
  exact ok (.inr h)

variable (choose : Check Setup) (cap : ℕ)

theorem bound (grind : g = 17 ∨ g = 18) (pos : 0 < fuel) :
    law {w | (run choose (shared w)).run.2.length ≤ cap ∧
      ∃ c, answer choose w = some c ∧ c.fuel = fuel ∧ ¬ Success aux w c} ≤
      risk fuel (commands fuel cap g) := by
  obtain ⟨exc,cost,ok⟩ := outside aux OracleProgramMachine.step (schedule aux choose)
    fuel (commands fuel cap g) grind
  refine (measure_mono ?_).trans cost
  rintro w ⟨le,c,hit,rfl,bad⟩
  by_contra no
  obtain ⟨clear,mine⟩ := ok w no c rfl
  obtain ⟨ns,_,valid⟩ := generated aux c 267 w _ pos clear mine
    (covered aux choose cap w c hit le)
  exact bad ⟨ns,valid⟩

theorem fixed (c : Setup) (grind : g = 17 ∨ g = 18) (pos : 0 < c.fuel) :
    law {w | ¬ Success aux w c} ≤ risk c.fuel (budget c.fuel 267 g) := by
  rw [← Nat.zero_add (budget c.fuel 267 g)]
  refine (measure_mono ?_).trans (bound aux c.fuel (.pure (some c)) 0 grind pos)
  intro w bad
  exact ⟨le_rfl,c,rfl,rfl,bad⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestProfilePost
