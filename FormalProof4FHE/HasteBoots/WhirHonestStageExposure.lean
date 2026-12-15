module
public import FormalProof4FHE.HasteBoots.WhirHonestStageRegistry
public import FormalProof4FHE.HasteBoots.WhirHonestScalarSearch

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestStageExposure
open InputIndexedOracle NativeTranscript WhirSharedMachine
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open WhirRowSearch (draw source streamKey)
open WhirForkExecution (Check scalar next)
open WhirGroundQueries (answer)
open WhirStageReader (Spec)
open WhirOtp (Memory)
open WhirHonestStageSampler (Plan generate)
open WhirStageExecution (coefficients)
noncomputable section

variable (profile : Digest) (fuel : ℕ)

theorem read (tag pre : Input) (u : World) (positive : 0 < fuel) :
    (draw profile tag pre fuel u).2.any (exposed (streamKey profile tag pre)) = true := by
  let ph := source profile tag pre
  let init := NativeFieldVector.initial ph 4
  have eq : draw profile tag pre fuel u =
      let d := NativeFieldVector.driveExecute goldilocksModulus fuel init u
      (d.1,.start ph.pending.input :: d.2) := by
    unfold draw
    rw [← TypedFieldRequest.drive_scalar,OracleProgram.run_bind,ObservationReplay.run_bind,
      TypedFieldRequest.run_beginScalar,NativeFieldVector.run_drive]
    rfl
  rw [eq]
  cases fuel with
  | zero => contradiction
  | succ n =>
    have head := TypedFieldRequest.drive_read_head goldilocksModulus u init (by change (4 : ℕ) ≠ 0; decide)
    rw [Nat.add_comm n 1,NativeFieldVector.drive_add]
    simp only [List.any_cons, exposed, Bool.false_or,List.any_append,Bool.or_eq_true]
    left
    apply List.any_eq_true.mpr
    refine ⟨_,List.mem_of_mem_head? (by rw [head]; exact rfl),?_⟩
    simp only [exposed,bytes_length,decide_eq_true_eq]
    exact ⟨rfl,by decide +kernel⟩

variable (w : World) {A B : Type}

/-- Every failure leaves evidence in the actual observation log. -/
def Traced (p : Check A) :=
  answer p w = none → ∃ tag pre, WhirGateFailure.Exhausted profile fuel w tag pre ∧
    (OracleProgram.run p (shared w)).run.2.any (exposed (streamKey profile tag pre)) = true

private theorem pure_ok (a : A) : Traced profile fuel w (.pure (some a)) := by
  intro h
  cases h

private theorem bind_ok {p : Check A} {f : A → Check B} (left : Traced profile fuel w p)
    (right : ∀ x, Traced profile fuel w (f x)) : Traced profile fuel w (next p f) := by
  unfold Traced answer next
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  cases h : (OracleProgram.run p (shared w)).run.1 with
  | none =>
    intro _
    obtain ⟨tag,pre,fail,obs⟩ := left h
    exact ⟨tag,pre,fail,by simp [List.any_append,obs]⟩
  | some x =>
    intro bad
    obtain ⟨tag,pre,fail,obs⟩ := right x bad
    exact ⟨tag,pre,fail,by simp [List.any_append,obs]⟩

variable (positive : 0 < fuel)
include positive

private theorem scalar_ok (tag pre : Input) : Traced profile fuel w (scalar profile fuel tag pre) := by
  intro h
  refine ⟨tag,pre,(WhirGateFailure.exhausted profile fuel w tag pre).mp h,?_⟩
  unfold scalar
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,List.any_append]
  rw [Bool.or_eq_true]
  exact .inl (read profile fuel tag pre (shared w) positive)

private theorem coeff_ok (r : ℕ) (pre : Input) :
    Traced profile fuel w (coefficients profile fuel r pre) := by
  induction r generalizing pre with
  | zero => exact pure_ok _ _ _ _
  | succ n ih =>
    rw [coefficients]
    exact bind_ok _ _ _ (scalar_ok _ _ _ positive _ _) fun x =>
      bind_ok _ _ _ (ih x.1) fun _ => pure_ok _ _ _ _

theorem stage {p r : ℕ} (cfg : Spec p r) (a : Memory) (s : Plan cfg) :
    Traced profile fuel w (generate cfg profile fuel a s) := by
  unfold generate
  exact bind_ok _ _ _ (scalar_ok _ _ _ positive _ _) fun _ =>
    bind_ok _ _ _ (scalar_ok _ _ _ positive _ _) fun _ =>
    bind_ok _ _ _ (coeff_ok _ _ _ positive _ _) fun _ =>
    bind_ok _ _ _ (scalar_ok _ _ _ positive _ _) fun _ =>
    bind_ok _ _ _ (scalar_ok _ _ _ positive _ _) fun _ => pure_ok _ _ _ _

variable {s t : WhirLookupRegistration.Setup} {n m k pl pk rl rr : ℕ}
    {l : Spec pl rl} {z : Spec pk rr} (a : Memory)
    (x : WhirHonestPackageSampler.Recipe l z s t n m k)

theorem combined : Traced profile fuel w (WhirHonestPackageSampler.generate profile fuel a x) := by
  unfold WhirHonestPackageSampler.generate WhirHonestStagePair.both
  apply bind_ok
  · exact bind_ok _ _ _ (stage _ _ _ positive _ _ _) fun _ =>
      bind_ok _ _ _ (stage _ _ _ positive _ _ _) fun _ => pure_ok _ _ _ _
  · exact fun _ => pure_ok _ _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestStageExposure
