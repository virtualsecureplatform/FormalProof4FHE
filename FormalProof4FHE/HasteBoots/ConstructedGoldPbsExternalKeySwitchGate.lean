module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchInputCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsValidationCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchGate
open NativeGoldKeySwitchPrefix (Context Prepared Outcome links inputContext nttProgram afterNTT)
open NativeGoldKeySwitchBinding (Bound)
open NativeGoldPackedFold (Table)
open NativeGoldKeySwitchInput (Work)
open NativeGoldRelationOpenings (Progress)
open ConstructedGoldPbsExternalKeySwitchBindingCost (Inputs binding_cost binding_growth)
open ConstructedGoldPbsExternalKeySwitchInputCost (input_cost)
open ConstructedGoldPbsExternalVerifier (observationWork)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open ConstructedGoldPbsExternalRadixCost (join)
open ClassicalGoldRoleBundle (Bundle parameters)
open InputIndexedOracle (World)
open OracleProgram (run bind Program)
noncomputable section

def Early {M : Type} : Outcome M → Prop
  | .bindingRejected | .countsRejected _ | .tableUnavailable _ | .input .. | .linksUnavailable .. => True
  | _ => False

inductive Gate (M : Type) where
  | stopped (out : Outcome M) (early : Early out)
  | ready (prepared : Prepared M)

def afterInput {M : Type} (ctx : Context) (bound : Bound) (table : Table) : NativeGoldKeySwitchInput.Outcome M → Program (Gate M)
  | .verification work (.done progress) => bind (links ctx bound table work progress) (fun prepared => .pure (match prepared with
    | none => .stopped (.linksUnavailable bound table work progress) trivial
    | some prepared => .ready prepared))
  | result => .pure (.stopped (.input bound table result) trivial)

def afterBinding {M : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler M) (mem : M) :
    Option Bound → Program (Gate M)
  | none => .pure (.stopped .bindingRejected trivial)
  | some bound => if NativeGoldKeySwitchWire.nttCounts ctx.input bound.digits then match NativeGoldKeySwitchTables.input ctx.input with
    | none => .pure (.stopped (.tableUnavailable bound) trivial)
    | some t => bind (NativeGoldKeySwitchInput.program (inputContext ctx bound t) single mem) (afterInput ctx bound t)
    else .pure (.stopped (.countsRejected bound) trivial)

def program {M : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler M) (mem : M) : Program (Gate M) :=
  bind (NativeGoldKeySwitchBinding.binding ctx.parent ctx.input) (afterBinding ctx single mem)

def resume {M : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M) :
    Gate M → Program (Outcome M)
  | .stopped out _ => .pure out
  | .ready prep => bind (nttProgram ctx prep batch) (afterNTT ctx prep single)

/-- The split at the first final-key transform preserves the returned value and the ordered
observation log, including the scheduler memory forwarded by the input opening. -/
theorem split_run {M : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler M)
    (batch : NativeGoldBatchPcsProgram.Scheduler M) (mem : M) (w : World) :
    (run (NativeGoldKeySwitchPrefix.program ctx single batch mem) w).run =
      (run (bind (program ctx single mem) (resume ctx single batch)) w).run := by
  have tail (bound : Bound) (t : Table) (out : NativeGoldKeySwitchInput.Outcome M) :
      (run (NativeGoldKeySwitchPrefix.afterInput ctx bound t single batch out) w).run =
        (run (bind (afterInput ctx bound t out) (resume ctx single batch)) w).run := by
    cases out with
    | verification work progress =>
      cases progress with
      | stopped => rfl
      | done final =>
        simp only [NativeGoldKeySwitchPrefix.afterInput,afterInput,OracleProgram.run_bind,ObservationReplay.run_bind]
        cases (run (links ctx bound t work final) w).run.1 <;>
          simp only [resume,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    | _ => rfl
  simp only [NativeGoldKeySwitchPrefix.program,program,OracleProgram.run_bind,ObservationReplay.run_bind]
  cases (run (NativeGoldKeySwitchBinding.binding ctx.parent ctx.input) w).run.1 with
  | none => simp only [afterBinding,resume,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  | some bound =>
    simp only [NativeGoldKeySwitchPrefix.afterBinding,afterBinding]
    split
    · cases NativeGoldKeySwitchTables.input ctx.input with
      | none => simp only [resume,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      | some t =>
        simp only [OracleProgram.run_bind,ObservationReplay.run_bind,tail,List.append_assoc]
    · simp only [resume,run,CanonicalTranscriptSampler.run_pure,List.append_nil]

private theorem links_cost {M : Type} (ctx : Context) (b : Bundle) (i : Inputs b ctx.input) (w : World)
    (bound : Bound) (t : Table) (work : Work) (progress : Progress M) :
    let log := (run (links ctx bound t work progress) w).run.2
    log.length ≤ 1 ∧ observationWork log ≤ 513 := by
  suffices fit : ConstructedGoldPbsValidationCost.Fits (links ctx bound t work progress) 1 from fit w
  unfold links
  rw [i.roles 2]
  apply ConstructedGoldPbsValidationCost.bind_fits (n := 0) (ConstructedGoldPbsValidationCost.public_key_fits b _ _ _)
  intro key
  cases key <;> exact ConstructedGoldPbsValidationCost.pure_fits _ _

/-- Cost from the monomial return through the public input opening and the final key-context
recheck. A successful gate retains the original key and initializes all fourteen NTT links. -/
theorem gate_cost {M : Type} (ctx : Context) (b : Bundle) (i : Inputs b ctx.input) (w : World)
    (single : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m v, (run (single p ws m) v).run.2 = []) (mem : M)
    (profile : (parameters b .finalInput).queries.val = 544) :
    let gate := (run (program ctx single mem) w).run
    let B := (NativeGoldPcsOpening.codec.encode ctx.input.proof.inputOpening).length
    let limit := ctx.parent.input.length+B+57843
    (∀ prep, gate.1 = .ready prep → prep.input.parent.input.length ≤ limit ∧ prep.bound.digits.val = 13 ∧
      ctx.input.proof.ntt.val.length = 14) ∧
      (¬Slow gate.2 w → gate.2.length ≤ 5*B+173 ∧ observationWork gate.2 ≤ 10000*limit+5*B+7182) := by
  intro gate B limit
  let front := (run (NativeGoldKeySwitchBinding.binding ctx.parent ctx.input) w).run
  have cost := binding_cost b ctx.input i ctx.parent w
  change front.2.length ≤ 13 ∧ observationWork front.2 ≤ 6669 at cost
  have firstOnly : front.2.length ≤ 5*B+173 ∧ observationWork front.2 ≤ 10000*limit+5*B+7182 := ⟨by omega,by omega⟩
  dsimp only [gate,program]
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
  cases got : front.1 with
  | none =>
    simp only [afterBinding,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact ⟨fun _ eq => by contradiction,fun _ => firstOnly⟩
  | some bound =>
    have growth := binding_growth b ctx.input i ctx.parent w bound got
    simp only [afterBinding]
    split
    next counts =>
      cases tableAt : NativeGoldKeySwitchTables.input ctx.input with
      | none =>
        simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
        exact ⟨fun _ eq => by contradiction,fun _ => firstOnly⟩
      | some t =>
        let known := (run (NativeGoldKeySwitchInput.program (inputContext ctx bound t) single mem) w).run
        let later := (run (afterInput ctx bound t known.1) w).run
        let cap := bound.parent.input.length+B+29487
        have paid := input_cost (inputContext ctx bound t) b i w tableAt profile single quiet mem
        change (∀ work final, known.1 = .verification work (.done final) → final.parent.input.length ≤ cap) ∧
          (¬Slow known.2 w → known.2.length ≤ 5*B+159 ∧ observationWork known.2 ≤ 10000*cap+5*B) at paid
        have le : cap ≤ limit := by dsimp only [cap,limit]; omega
        have tail : (∀ prep, later.1 = .ready prep → prep.input.parent.input.length ≤ limit ∧ prep.bound.digits.val = 13 ∧
            ctx.input.proof.ntt.val.length = 14) ∧ later.2.length ≤ 1 ∧ observationWork later.2 ≤ 513 := by
          cases status : known.1 with
          | verification work res =>
            cases res with
            | stopped => dsimp only [later]; rw [status]; exact ⟨fun _ eq => by contradiction,Nat.zero_le _,Nat.zero_le _⟩
            | done final =>
              have prev := (paid.1 _ _ status).trans le
              have price := links_cost ctx b i w bound t work final
              dsimp only [later]; rw [status]
              simp only [afterInput,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
              refine ⟨?_,price⟩
              cases found : (run (links ctx bound t work final) w).run.1 with
              | none => exact fun _ eq => by contradiction
              | some prep =>
                intro p eq
                cases eq
                have orig := NativeGoldKeySwitchPrefix.links_origin _ _ _ _ _ _ _ found
                have count := NativeGoldKeySwitchWire.nttCounts_spec _ _ counts
                rw [orig.2.2.2.1,orig.1]
                rw [growth.1] at count
                exact ⟨prev,growth.1,count⟩
          | _ => dsimp only [later]; rw [status]; exact ⟨fun _ eq => by contradiction,Nat.zero_le _,Nat.zero_le _⟩
        simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
        refine ⟨tail.1,?_⟩
        change ¬Slow (front.2++(known.2++later.2)) w → _
        intro safe
        have sub := safe_of_subset safe (List.subset_append_right ..)
        obtain ⟨h,v⟩ := paid.2 (safe_of_subset sub (List.subset_append_left ..))
        change (front.2++(known.2++later.2)).length ≤ _ ∧ observationWork (front.2++(known.2++later.2)) ≤ _
        simp only [List.length_append,join]
        exact ⟨by omega,by omega⟩
    next =>
      simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      exact ⟨fun _ eq => by contradiction,fun _ => firstOnly⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchGate
