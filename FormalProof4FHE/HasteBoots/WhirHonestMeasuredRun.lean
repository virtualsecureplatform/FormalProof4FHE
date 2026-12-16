module
public import FormalProof4FHE.HasteBoots.WhirHonestWindowRelease
import all FormalProof4FHE.HasteBoots.WhirHonestWireRun

@[expose] public section
/-! An accepted primary log fits inside the monitored verifier transcript. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestMeasuredRun
open WhirHonestWireRun (Finished selected selectedRaw atState Matched)
open WhirHonestWireLift (Passed inner decodedAt)
open WhirHonestOuterTransfer (limit)
open WhirSharedMachine (history)
open WhirRepresentative (step)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (program Selection)
open WhirHonestOuterRun (core)
open WhirHonestAdaptivePlan (cost result)
open WhirHonestWirePrefix (samePrefix)
open WhirHonestOuterRun (raw)
open WhirHonestAdaptivePlan (value)
open WhirForkVerifier (Result)
open WhirHonestQueryRule (verify verifier)
open WhirHonestQueryState (decode)
open WhirHonestWireIndex (room changeFixed changeCase)
open WhirHonestQueryPhases (read)
open WhirHonestQueryState (State)
open InputIndexedOracle NativeTranscript
open WhirLogSelection (Case)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestAdaptiveWire (select)
open WhirHonestWireBinding (primary)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open NativeRootMessage (Digest)
open WhirHonestQueryState (collectState)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)


open WhirTableInput (groups payload)
open WhirHonestAdaptivePlan (charge)

theorem included (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr)
    (w : World) (ok : Passed c w) :
    cost (primary c hl hr) w ≤ cost (raw c) w := by
  let _ := c.nz
  obtain ⟨v,h⟩ := Option.ne_none_iff_exists'.mp ok
  have hit := WhirHonestOuterRun.accepted c hl hr w v h
  have log := WhirHonestWireBinding.complete (primary c hl hr) c.budget w _ hit
  have eq := WhirFinishedAudit.run_eq c.l c.z c.pow18 c.d c.budget c.fuel c.attempts
    c.mode c.reg c.ctx (groups c.left c.rl hl) (groups c.right c.rr hr) c.x c.y c.lc c.rc
    (payload c.left c.rl hl) (payload c.right c.rr hr) w
  dsimp only at eq
  unfold cost raw WhirInputAudit.verifier
  rw [dite_eq_left (And.intro hl hr),WhirInputAudit.screened]
  unfold WhirInputAudit.base
  rw [eq]
  dsimp only
  rw [List.length_append]
  exact (congrArg List.length log.symm).le.trans (Nat.le_add_right _ _)

def Included (c : Case) (w : World) (n : ℕ) :=
  ∀ hl hr, cost (primary c hl hr) w ≤ n

private theorem resized (q : ℕ) (c : Case) (w : World) (ok : Passed c w) :
    Included (changeCase q c) w (cost (raw c) w) := by
  intro hl hr
  erw [WhirHonestWireIndex.samePrimary q c hl hr]
  exact included c hl hr w ok

theorem checked (q : ℕ) (st : State) (w : World)
    (ok : value (verify u (WhirHonestQueryPhases.read u recipes space fields st.1) st.2) w ≠ none) :
    Included (compiled (decode (changeFixed q u) recipes (room q u recipes space) fields st))
      w (cost (verify u (WhirHonestQueryPhases.read u recipes space fields st.1) st.2) w) := by
  rw [decodedAt q u recipes space fields]
  have pass := inner u (WhirHonestQueryPhases.read u recipes space fields st.1) st.2 w ok
  unfold verify cost
  rw [WhirLookupRegistration.monitored]
  exact resized q (compiled (decode u recipes space fields st)) w pass

private theorem compose {X : Type} {br ks : WhirLookupRegistration.Setup} {index n m k : ℕ} [NeZero k]
    (pow18 : Bool) (pr ctx : Digest) (t cap : ℕ) (pre : OracleProgram.Program X)
    (choose : X → Selection br ks index n m k)
    (accept : X → OracleProgram.Program (Option (Result k)))
    (check : X → OracleProgram.Program (Option Unit)) (w : World)
    (pass : ∀ st, value (check st) w ≠ none →
      ∃ v, value (accept st) w = some v ∧
        (history (step k) t (core pow18 pr ctx cap (choose st)) w).1 = .inr (some v))
    (sub : ∀ st, value (check st) w ≠ none →
      cost (core pow18 pr ctx cap (choose st)) w ≤ cost (check st) w)
    (small : cost (OracleProgram.bind pre check) w ≤ cap)
    (yes : value (OracleProgram.bind pre check) w ≠ none) :
    cost pre w ≤ cap ∧
    WhirHonestWindowScalar.Fits pre cap t (step k) (program pow18 pr ctx cap pre choose) w ∧
    ∃ v, value (accept (answer pre w)) w = some v ∧
      (history (step k) cap (program pow18 pr ctx cap pre choose) w).1 = .inr (some v) := by
  rw [result] at yes
  rw [charge] at small
  obtain ⟨v,raw,hit⟩ := pass (answer pre w) yes
  have run := (WhirPrefixCongruence.done t _).mp hit
  refine ⟨(Nat.le_add_right _ _).trans small, .inr (WhirHonestWindowTrials.suffix pre cap t
    (fun x => core pow18 pr ctx cap (choose x)) w run.1),v,raw,?_⟩
  rw [WhirPrefixCongruence.done]
  let f := fun x => core pow18 pr ctx cap (choose x)
  change cost (OracleProgram.bind pre f) w ≤ cap ∧ value (OracleProgram.bind pre f) w = some v
  rw [charge,result]
  exact ⟨(Nat.add_le_add_left (sub _ yes) _).trans small,run.2⟩

open WhirHonestWindowMatched (Fits)

private theorem short (z : WhirHonestQuerySchedule.Job u × World)
    (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) (w : World) (n : ℕ)
    (h : Included (compiled (WhirHonestQueryState.finish u z rs)) w n) :
    let _ := u.base.nz
    cost (core u.base.pow18 u.base.d u.base.ctx u.base.budget
      (WhirHonestAdaptiveWire.pick u posL posR z rs)) w ≤ n :=
  h posL posR

private theorem assemble (w : World) (t : ℕ) (check : State → OracleProgram.Program (Option Unit))
    (small : cost (OracleProgram.bind (collectState u recipes space aux l fields) check) w ≤ u.base.budget)
    (sub : ∀ st, value (check st) w ≠ none →
      Included (compiled (decode u recipes space fields st)) w (cost (check st) w))
    (yes : value (OracleProgram.bind (collectState u recipes space aux l fields) check) w ≠ none)
    (pass : ∀ st, value (check st) w ≠ none →
      Finished t (compiled (decode u recipes space fields st)) w) :
    cost (collectState u recipes space aux l fields) w ≤ u.base.budget ∧
    Fits u recipes space aux l fields posL posR t w ∧
    Matched u recipes space aux l fields posL posR w := by
  let _ := u.base.nz
  exact compose u.base.pow18 u.base.d u.base.ctx t u.base.budget
    (collectState u recipes space aux l fields) (select u recipes space fields posL posR)
    (selectedRaw u recipes space fields) check w
    (fun st h => selected t u posL posR (WhirHonestQueryPhases.read u recipes space fields st.1) st.2 w (pass st h))
    (fun st h => short u posL posR (WhirHonestQueryPhases.read u recipes space fields st.1) st.2 w _ (sub st h)) small yes

theorem transfer (cap : ℕ) (le : u.base.budget ≤ cap) (w : World)
    (small : cost (verifier u recipes space aux l fields) w ≤ cap)
    (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    let v := changeFixed cap u
    let r := room cap u recipes space
    cost (collectState v recipes r aux l fields) w ≤ cap ∧
    Fits v recipes r aux l fields posL posR u.base.budget w ∧
    Matched v recipes r aux l fields posL posR w := by
  let _ := u.base.nz
  let v := changeFixed cap u
  let r := room cap u recipes space
  let pre := collectState v recipes r aux l fields
  let check := fun st : State => verify u (WhirHonestQueryPhases.read u recipes space fields st.1) st.2
  have eq : pre = collectState u recipes space aux l fields := samePrefix cap u recipes space aux l fields
  have yes : cost (OracleProgram.bind pre check) w ≤ cap ∧ value (OracleProgram.bind pre check) w ≠ none := by
    rw [eq]
    unfold verifier at ok small
    split at ok
    · rename_i pass
      rw [ite_eq_left pass] at small
      exact ⟨small,ok⟩
    · exact (ok rfl).elim
  exact assemble v recipes r aux l fields posL posR w u.base.budget check yes.1
    (fun st => checked u recipes space fields cap st w) yes.2
    (fun st => atState cap u recipes space fields st le w)

end
end FormalProof4FHE.HasteBoots.WhirHonestMeasuredRun
