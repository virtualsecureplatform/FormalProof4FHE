module
public import FormalProof4FHE.HasteBoots.WhirHonestPostReplay

@[expose] public section
/-! Charge each distinct profile once across the entire post-eta log.
One exceptional set covers all four adaptive nonce searches. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPostRisk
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

def profiles : Finset Digest :=
  {aux.first.profile,aux.second.profile,aux.third.profile,aux.last.profile}

/-- One difficulty is fixed before the run. The seed can still be chosen adaptively. -/
theorem nonce (grind : g = 17 ∨ g = 18) :
    law (WhirPowRetries.any_seed g (WhirHonestMining.cap g 267)) ≤ 15 / 2^133 := by
  have size : (256 : ℚ)^32 * (1000 / 2718)^267 ≤ 15 / 2^133 := by decide +kernel
  have fit : 2^g * 267 ≤ 2^64 := by rcases grind with rfl|rfl <;> decide
  refine (WhirPowRetries.uniform g grind _ fit).trans ?_
  rw [pow_mul]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le
    (WhirRoundTail.batch g grind) 267) zero_le).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  have real : (256 : ℝ)^32 * (1000 / 2718)^267 ≤ 15 / 2^133 := by
    have h := (Rat.cast_le (K := ℝ)).mpr size
    push_cast at h
    exact h
  simpa using real

def risk (fuel limit : ℕ) :=
  (profiles aux).card * ((limit : ENNReal) * loss fuel) + 15 / 2^133

def Success (w : World) (c : Setup) :=
  ∃ ns, Small g 267 ns ∧ ¬ Rejected aux w c ns

variable {M A : Type} (step : M → OracleMachine.Command M A) (start : M)
    (fuel limit : ℕ)

theorem outside (grind : g = 17 ∨ g = 18) :
    ∃ exc : Set World, law exc ≤ risk aux fuel limit ∧
      ∀ w ∉ exc, ∀ c : Setup, c.fuel = fuel →
        Clear aux c w (history step limit start w).2 ∧ Good g 267 w := by
  let events := fun pr => bad step start pr fuel limit
  let failed := ⋃ pr ∈ profiles aux, events pr
  have size : law failed ≤ (profiles aux).card * ((limit : ENNReal) * loss fuel) := by
    refine (measure_biUnion_finset_le (profiles aux) events).trans ?_
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (s := profiles aux)
        (fun pr _ => WhirHonestStageHistory.bound step start pr fuel limit)
  refine ⟨failed ∪ WhirPowRetries.any_seed g (WhirHonestMining.cap g 267),(measure_union_le _ _).trans
    (add_le_add size (nonce grind)),?_⟩
  intro w ok c eq
  have safe (pr) (mem : pr ∈ profiles aux) :
      WhirHonestCovered.Enough w (history step limit start w).2 pr c.fuel := by
    rw [eq]
    intro tag pre hit out
    exact ok (.inl (Set.mem_iUnion₂.mpr ⟨pr,mem,tag,pre,hit,out⟩))
  refine ⟨⟨safe _ (by simp [profiles]),safe _ (by simp [profiles]),
    safe _ (by simp [profiles]),safe _ (by simp [profiles])⟩,?_⟩
  intro h
  exact ok (.inr h)

variable (choose : Check Setup) (cap : ℕ)

def schedule := next choose fun c => program aux c 267

def commands (fuel cap g : ℕ) := cap + budget fuel 267 g

theorem covered (w : World) (c : Setup) (hit : answer choose w = some c)
    (le : (run choose (shared w)).run.2.length ≤ cap) :
    (run (program aux c 267) (shared w)).run.2.Sublist
      (history OracleProgramMachine.step (commands c.fuel cap g) (schedule aux choose) w).2 := by
  let p := schedule aux choose
  have eq : (run p (shared w)).run.2 = (run choose (shared w)).run.2 ++
      (run (program aux c 267) (shared w)).run.2 := by
    unfold p schedule next
    unfold answer at hit
    rw [OracleProgram.run_bind,ObservationReplay.run_bind,hit]
  have size : (run p (shared w)).run.2.length ≤ commands c.fuel cap g := by
    rw [eq,List.length_append]
    exact Nat.add_le_add le (bounded aux c 267 w)
  unfold history
  rw [OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data p (shared w) _).1,
    List.take_of_length_le size,eq]
  exact List.sublist_append_right _ _

theorem bound (grind : g = 17 ∨ g = 18) (pos : 0 < fuel) :
    law {w | (run choose (shared w)).run.2.length ≤ cap ∧
      ∃ c, answer choose w = some c ∧ c.fuel = fuel ∧ ¬ Success aux w c} ≤
      risk aux fuel (commands fuel cap g) := by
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
    law {w | ¬ Success aux w c} ≤ risk aux c.fuel (budget c.fuel 267 g) := by
  rw [← Nat.zero_add (budget c.fuel 267 g)]
  refine (measure_mono ?_).trans (bound aux c.fuel (.pure (some c)) 0 grind pos)
  intro w bad
  exact ⟨le_rfl,c,rfl,rfl,bad⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestPostRisk
