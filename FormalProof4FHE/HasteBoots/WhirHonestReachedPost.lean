module
public import FormalProof4FHE.HasteBoots.WhirHonestReachedReplay

public import FormalProof4FHE.HasteBoots.WhirHonestProfilePost

@[expose] public section
/-! Count only reached seeds for all four post-eta nonce searches. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReachedPost
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirSharedMachine (shared history)
open WhirOodBinding (Auxiliary)
open WhirHonestChain (Setup)
open WhirHonestFailure (Rejected)
open WhirHonestPostReplay (Small Clear)
open WhirHonestPostChain (budget program bounded)
open WhirHonestStageHistory (bad)
open WhirHonestScalarLoss (loss)
open WhirHonestReachedReplay (generated)
open WhirForkExecution (Check next)
open WhirGroundQueries (answer)
open OracleProgram (run)
open scoped Classical
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g)

open WhirHonestPostRisk (Success)

theorem perSeed (grind : g = 17 ∨ g = 18) :
    WhirPowRetries.miss g ^ WhirHonestMining.cap g 128 ≤ 1 / 2^184 := by
  have size : (1000 / 2718 : ℚ)^128 ≤ 1 / 2^184 := by decide +kernel
  rw [WhirHonestMining.cap,pow_mul]
  refine (pow_le_pow_left₀ zero_le (WhirRoundTail.batch g grind) 128).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  have real : (1000 / 2718 : ℝ)^128 ≤ 1 / 2^184 := by
    have h := (Rat.cast_le (K := ℝ)).mpr size
    push_cast at h
    exact h
  simpa using real

theorem nonce (grind : g = 17 ∨ g = 18) (limit : ℕ) (le : limit ≤ 2^51) :
    (limit : ENNReal) * WhirPowRetries.miss g ^ WhirHonestMining.cap g 128 ≤ 1 / 2^133 := by
  refine (mul_le_mul (show (limit : ENNReal) ≤ 2^51 by exact_mod_cast le)
    (perSeed grind) zero_le zero_le).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

def risk (fuel limit : ℕ) := (limit : ENNReal) * loss fuel + limit * (1 / 2^184)

variable {M A : Type} (step : M → OracleMachine.Command M A) (start : M)
    (fuel limit : ℕ)

theorem outside (grind : g = 17 ∨ g = 18) :
    ∃ exc : Set World, law exc ≤ risk fuel limit ∧
      ∀ w ∉ exc, ∀ c : Setup, c.fuel = fuel →
        Clear aux c w (history step limit start w).2 ∧ WhirHonestReachedMining.Ready g 128 w (history step limit start w).2 := by
  let failed : Set World := {w | ∃ pr, w ∈ bad step start pr fuel limit}
  have size : law failed ≤ (limit : ENNReal) * loss fuel :=
    WhirHonestProfileSearch.search step start fuel limit
  have fit : WhirHonestMining.cap g 128 ≤ 2^64 := by rcases grind with rfl|rfl <;> decide
  have retry := (WhirHonestReachedSeed.search step start g _ grind fit limit).trans
    (mul_le_mul_of_nonneg_left (perSeed grind) zero_le)
  refine ⟨failed ∪ _,(measure_union_le _ _).trans (add_le_add size retry),?_⟩
  intro w ok c eq
  have safe (pr) :
      WhirHonestCovered.Enough w (history step limit start w).2 pr c.fuel := by
    rw [eq]
    intro tag pre hit out
    exact ok (.inl (⟨pr,tag,pre,hit,out⟩))
  refine ⟨⟨safe _,safe _,
    safe _,safe _⟩,?_⟩
  exact ⟨by decide,Classical.byContradiction fun h => ok (.inr h)⟩

variable (choose : Check Setup) (cap : ℕ)

def schedule := next choose fun c => program aux c 128

def commands (fuel cap g : ℕ) := cap + budget fuel 128 g

theorem covered (w : World) (c : Setup) (hit : answer choose w = some c)
    (le : (run choose (shared w)).run.2.length ≤ cap) :
    (run (program aux c 128) (shared w)).run.2.Sublist
      (history OracleProgramMachine.step (commands c.fuel cap g) (schedule aux choose) w).2 := by
  let p := schedule aux choose
  have eq : (run p (shared w)).run.2 = (run choose (shared w)).run.2 ++
      (run (program aux c 128) (shared w)).run.2 := by
    unfold p schedule next
    unfold answer at hit
    rw [OracleProgram.run_bind,ObservationReplay.run_bind,hit]
  have size : (run p (shared w)).run.2.length ≤ commands c.fuel cap g := by
    rw [eq,List.length_append]
    exact Nat.add_le_add le (bounded aux c 128 w)
  unfold history
  rw [OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data p (shared w) _).1,
    List.take_of_length_le size,eq]
  exact List.sublist_append_right _ _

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
  obtain ⟨ns,_,valid⟩ := generated aux c 128 w _ pos clear mine
    (covered aux choose cap w c hit le)
  have grow : WhirHonestMining.cap g 128 ≤ WhirHonestMining.cap g 267 :=
    Nat.mul_le_mul_left _ (by decide)
  obtain ⟨⟨a,b,d,f⟩,pass⟩ := valid
  exact bad ⟨ns,⟨a.trans_le grow,b.trans_le grow,d.trans_le grow,f.trans_le grow⟩,pass⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestReachedPost
