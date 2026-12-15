module
public import FormalProof4FHE.HasteBoots.WhirHonestStageExposure
public import FormalProof4FHE.HasteBoots.NativeBabyBearLookupLogBudget
public import FormalProof4FHE.HasteBoots.WhirPrefixCongruence

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestStageRisk
open InputIndexedOracle NativeTranscript WhirSharedMachine
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open WhirForkExecution (Check scalar next)
open WhirStageReader (Spec)
open WhirOtp (Memory)
open WhirHonestStageSampler (Plan generate)
open WhirStageExecution (coefficients)
open NativeBabyBearLookupLogBudget (Entries fieldRequest_entries)
open WhirHonestStageRegistry (Ready)
open MeasureTheory
noncomputable section

variable (pr : Digest) (fuel : ℕ) (w : World) {A B : Type}

private theorem seqCost {p : Check A} {f : A → Check B} {u v : ℕ}
    (h : Entries p w u) (g : ∀ x, Entries (f x) w v) : Entries (next p f) w (u+v) := by
  unfold next
  apply Entries.bind _ _ _ _ _ h
  cases (OracleProgram.run p w).run.1 with
  | none => exact Entries.pure _ _ _
  | some x => exact g x

private theorem scalarCost (tag pre : Input) : Entries (scalar pr fuel tag pre) w (fuel+3) := by
  unfold scalar
  apply Entries.bind _ _ _ (fuel+3) 0
  · exact fieldRequest_entries goldilocksModulus fuel
      (NativeExtensionRequest.prepare (TypedFieldRequest.prepare ⟨pre,pr⟩ .scalar) 4 7) tag 4 w
  · cases (OracleProgram.run (TypedFieldRequest.extension goldilocksModulus 4 7 fuel
      ⟨pre,pr⟩ .scalar tag 1) w).run.1 with
    | suspended _ => exact Entries.pure _ _ _
    | finished st tr =>
      change Entries (WhirForkExecution.guard _ _) w 0
      unfold WhirForkExecution.guard
      split <;> exact Entries.pure _ _ _

private theorem coeffCost (r : ℕ) (pre : Input) :
    Entries (coefficients pr fuel r pre) w (r*(fuel+3)) := by
  induction r generalizing pre with
  | zero => exact Entries.pure _ _ _
  | succ n ih =>
    rw [coefficients,Nat.succ_mul, Nat.add_comm (n*(fuel+3))]
    apply seqCost w (scalarCost _ _ _ _ _)
    intro x
    apply seqCost (v := 0) w (ih x.1)
    exact fun _ => Entries.pure _ _ _

theorem stageCost {p r : ℕ} (cfg : Spec p r) (a : Memory) (s : Plan cfg) :
    Entries (generate cfg pr fuel a s) w ((r+4)*(fuel+3)) := by
  let d := fuel+3
  rw [show (r+4)*(fuel+3) = d+(d+(r*d+(d+(d+0)))) by unfold d; ring]
  unfold generate
  apply seqCost w (scalarCost _ _ _ _ _)
  intro
  apply seqCost w (scalarCost _ _ _ _ _)
  intro
  apply seqCost w (coeffCost _ _ _ _ _)
  intro
  apply seqCost w (scalarCost _ _ _ _ _)
  intro
  apply seqCost w (scalarCost _ _ _ _ _)
  exact fun _ => Entries.pure _ _ _

variable {s t : WhirLookupRegistration.Setup} {n m k pl pk rl rr : ℕ}
    {l : Spec pl rl} {z : Spec pk rr} (a : Memory)
    (x : WhirHonestPackageSampler.Recipe l z s t n m k)

theorem packageCost :
    Entries (WhirHonestPackageSampler.generate pr fuel a x) w ((rl+rr+8)*(fuel+3)) := by
  rw [show (rl+rr+8)*(fuel+3) = ((rl+4)*(fuel+3)+((rr+4)*(fuel+3)+0))+0 by ring]
  unfold WhirHonestPackageSampler.generate WhirHonestStagePair.both
  apply seqCost w
  · apply seqCost w (stageCost _ _ _ _ _ _)
    intro
    apply seqCost w (stageCost _ _ _ _ _ _)
    exact fun _ => Entries.pure _ _ _
  · exact fun _ => Entries.pure _ _ _

theorem bound (positive : 0 < fuel) :
    law {u | ¬ Ready pr fuel a u x} ≤
      (((rl+rr+8)*(fuel+3) : ℕ) : ENNReal) * WhirHonestScalarLoss.loss fuel := by
  let prog := WhirHonestPackageSampler.generate pr fuel a x
  let q := (rl+rr+8)*(fuel+3)
  refine (measure_mono ?_).trans
    (WhirHonestScalarSearch.search OracleProgramMachine.step prog pr fuel q)
  intro u bad
  have fail : WhirGroundQueries.answer prog u = none := by
    unfold WhirGroundQueries.answer
    cases h : (OracleProgram.run prog (shared u)).run.1 with
    | none => rfl
    | some msg =>
      exfalso
      apply bad
      apply (WhirHonestPackageSampler.success pr fuel a x).mp
      exact ⟨msg,_,Prod.ext h rfl⟩
  obtain ⟨tag,pre,out,obs⟩ := WhirHonestStageExposure.combined pr fuel u positive a x fail
  refine ⟨tag,pre,?_,out⟩
  unfold seen history
  rw [OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data prog (shared u) q).1,
    List.take_of_length_le (packageCost pr fuel (shared u) a x)]
  exact obs

end
end FormalProof4FHE.HasteBoots.WhirHonestStageRisk
