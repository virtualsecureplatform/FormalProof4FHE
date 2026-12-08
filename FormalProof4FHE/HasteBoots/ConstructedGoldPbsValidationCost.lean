module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetupVolume
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRootWork
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsValidationCost
open ClassicalGoldRoleBundle (Bundle)
open NativeBrakedownContext (Parameters)
open NativeGoldBlockCode (Stored)
open NativeGoldPbsParameters (retained contextInput context_exact main finalSources publicKey)
open NativeGoldPbsValidation (checkTasks helperTask sourceTasks canonicalSetup validate)
open NativeGoldPbsSetupWire (Setup)
open NativeUsizeMessage (Usize)
open ConstructedGoldPbsExternalVerifier (observationWork)
open OracleProgram (Program run bind)
open InputIndexedOracle (World)
noncomputable section

/-- Each retained role's context hash contributes at most 513 units, including the call. -/
private def Fits {A : Type} (p : Program A) (n : ℕ) : Prop :=
  ∀ w, let log := (run p w).run.2
       log.length ≤ n ∧ observationWork log ≤ 513*n

private theorem pure_fits {A : Type} (a : A) (n : ℕ) : Fits (.pure a) n :=
  fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩

private theorem bind_fits {A B : Type} {p : Program A} {f : A → Program B} {m n : ℕ}
    (first : Fits p m) (next : ∀ v, Fits (f v) n) : Fits (bind p f) (m+n) := by
  intro w
  have h := first w
  have k := next (run p w).run.1 w
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,List.length_append,observationWork,
    ClosedByteMachineRootBudget.inputWork_append,Nat.mul_add] at *
  omega

private theorem context_fits (p : Parameters Stored) (small : (contextInput p).length ≤ 512) :
    Fits (NativeBrakedownContext.context NativeGoldBlockCode.description.row p) 1 := by
  intro w
  rw [context_exact]
  change 1 ≤ 1 ∧ 1+((contextInput p).length+0) ≤ 513
  omega

private theorem tasks_fit (tasks : List (Parameters Stored × (Unit → Bool)))
    (small : ∀ t ∈ tasks, (contextInput t.1).length ≤ 512) : Fits (checkTasks tasks) tasks.length := by
  induction tasks with
  | nil => exact pure_fits _ _
  | cons t ts ih =>
    simp only [checkTasks,List.length_cons]
    split
    · rw [Nat.add_comm]
      apply bind_fits (context_fits t.1 (small _ List.mem_cons_self))
      intro context
      cases context with
      | none => exact pure_fits _ _
      | some _ => exact ih (fun item h => small _ (List.mem_cons_of_mem _ h))
    · exact pure_fits _ _

private theorem role_small (b : Bundle) (i : Fin 17) : (contextInput (retained b i)).length ≤ 512 :=
  ConstructedGoldPbsSetupInputLengths.context_bytes b (NativeGoldPbsParameters.stages i)

private theorem sources_fit (b : Bundle) (width vars : Usize) (indices : List (Fin 17)) :
    Fits (checkTasks (sourceTasks width vars (indices.map (retained b)))) indices.length := by
  have fit := tasks_fit (sourceTasks width vars (indices.map (retained b))) (by
    intro t h
    obtain ⟨p,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact role_small b i)
  simpa only [sourceTasks,List.length_map] using fit

private theorem public_key_fits (b : Bundle) (i : Fin 17) (d : NativeRootMessage.Digest) (roots : NativePrefixCodec.Vector NativeRootMessage.Digest) :
    Fits (publicKey (retained b i) d roots) 1 := by
  unfold publicKey
  apply bind_fits (n := 0) (context_fits _ (role_small b i))
  intro digest
  cases digest <;> exact pure_fits _ _

private theorem canonical_fits (b : Bundle) (s : Setup) : Fits (canonicalSetup (retained b) s) 6 := by
  unfold canonicalSetup
  split
  · exact pure_fits _ _
  · dsimp only
    apply bind_fits (m := 4) (n := 2)
    · apply tasks_fit
      intro task mem
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
      fin_cases i
      · exact role_small b 2
      · exact role_small b 5
      · exact role_small b 13
      · exact role_small b 16
    · intro valid
      split
      · apply bind_fits (n := 1) (public_key_fits b 2 _ _)
        intro binary
        cases binary with
        | none => exact pure_fits _ _
        | some _ => exact bind_fits (n := 0) (public_key_fits b 13 _ _) (fun _ => pure_fits _ _)
      · exact pure_fits _ _

theorem validation_cost (b : Bundle) (s : Setup) (w : World) :
    let log := (run (validate (retained b) s) w).run.2
    log.length ≤ 22 ∧ observationWork log ≤ 11286 := by
  suffices Fits (validate (retained b) s) 22 from this w
  unfold validate
  split
  · exact pure_fits _ _
  · split
    · exact pure_fits _ _
    · apply bind_fits (m := 10) (n := 12) (sources_fit b _ _ [0,1,2,3,4,10,6,7,8,9])
      intro valid
      split
      · exact pure_fits _ _
      · apply bind_fits (m := 2) (n := 10)
        · apply tasks_fit
          intro task h
          simp only [List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl | rfl
          · exact role_small b 5
          · exact role_small b 16
        · intro helpers
          split
          · exact pure_fits _ _
          · split
            · exact pure_fits _ _
            · split
              · exact pure_fits _ _
              · apply bind_fits (m := 4) (n := 6) (sources_fit b _ _ [11,12,14,15])
                intro finalValid
                split
                · exact pure_fits _ _
                · exact bind_fits (n := 0) (canonical_fits b s) (fun _ => by split <;> exact pure_fits _ _)

private theorem collect_fits (parameters : List (Parameters Stored))
    (small : ∀ p ∈ parameters, (contextInput p).length ≤ 512) :
    Fits (NativeGoldPbsParameters.collect parameters) parameters.length := by
  induction parameters with
  | nil => exact pure_fits _ _
  | cons head rest ih =>
    rw [List.length_cons,Nat.add_comm]
    apply bind_fits (context_fits head (small _ List.mem_cons_self))
    intro digest
    cases digest with
    | none => exact pure_fits _ _
    | some _ =>
      exact bind_fits (n := 0) (ih (fun p h => small p (List.mem_cons_of_mem _ h))) (fun _ => pure_fits _ _)

private theorem contexts_fit (b : Bundle) : Fits (NativeGoldPbsParameters.contexts (retained b)) 17 := by
  unfold NativeGoldPbsParameters.contexts
  apply bind_fits (m := 17) (n := 0)
  · apply collect_fits (List.ofFn (retained b))
    intro p h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact role_small b i
  · intro digests
    cases digests with
    | none => exact pure_fits _ _
    | some values =>
      by_cases h : values.length < 2^64
      · dsimp only
        rw [dite_eq_left h]
        exact pure_fits _ _
      · dsimp only
        rw [dite_eq_right h]
        exact pure_fits _ _

/-- Revalidation and construction of the seventeen context digests in the
version-12 binding. Appending the frame makes no oracle calls. -/
theorem inner_binding_cost (b : Bundle) (s : Setup) (statement : NativeGoldPbsSetupWire.Statement)
    (sources : NativeGoldPbsSetupWire.Sources) (parent : NativeTranscript.Transcript) (w : World) :
    let log := (run (NativeGoldPbsInnerBinding.start (retained b) s statement sources parent) w).run.2
    log.length ≤ 39 ∧ observationWork log ≤ 20007 := by
  suffices Fits (NativeGoldPbsInnerBinding.start (retained b) s statement sources parent) 39 from this w
  unfold NativeGoldPbsInnerBinding.start
  apply bind_fits (m := 22) (n := 17) (validation_cost b s)
  intro valid
  split
  · cases checked : NativeGoldPbsValidation.decomposition s.config with
    | none => exact pure_fits _ _
    | some pair =>
      rcases pair with ⟨length,digits⟩
      dsimp only
      split
      · exact bind_fits (n := 0) (contexts_fit b) (fun _ => pure_fits _ _)
      · exact pure_fits _ _
  · exact pure_fits _ _

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsValidationCost
