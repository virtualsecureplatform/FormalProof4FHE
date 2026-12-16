module
public import FormalProof4FHE.HasteBoots.WhirHonestWireLift

@[expose] public section
/-! Combine the collector and the accepted primary log without assuming spare commands. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWireRun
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

variable (q : ℕ)
variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

def Finished (c : Case) (w : World) :=
  ∀ hl hr, ∃ v, value (raw c) w = some v ∧
    (history (step c.k) q (primary c hl hr) w).1 = .inr (some v)

theorem resize (c : Case) (le : c.budget ≤ q) (w : World) (ok : Passed c w) :
    Finished c.budget (changeCase q c) w := by
  intro hl hr
  obtain ⟨v,h⟩ := Option.ne_none_iff_exists'.mp ok
  refine ⟨v,WhirHonestWireIndex.accepted q c hl hr le w v h,?_⟩
  erw [WhirHonestWireIndex.samePrimary q c hl hr]
  exact WhirHonestOuterRun.accepted c hl hr w v h

theorem atState (st : State) (le : u.base.budget ≤ q)
    (w : World) (ok : value (verify u (WhirHonestQueryPhases.read u recipes space fields st.1) st.2) w ≠ none) :
    Finished u.base.budget (compiled (decode (changeFixed q u) recipes (room q u recipes space) fields st)) w := by
  rw [decodedAt q u recipes space fields]
  exact resize q (compiled (decode u recipes space fields st)) le w
    (inner u (WhirHonestQueryPhases.read u recipes space fields st.1) st.2 w ok)

private theorem compose {X : Type} {br ks : WhirLookupRegistration.Setup} {index n m k : ℕ} [NeZero k]
    (pow18 : Bool) (pr ctx : Digest) (t cap : ℕ) (pre : OracleProgram.Program X)
    (choose : X → Selection br ks index n m k)
    (accept : X → OracleProgram.Program (Option (Result k)))
    (check : X → OracleProgram.Program (Option Unit)) (w : World)
    (room : cost pre w + t ≤ cap)
    (pass : ∀ st, value (check st) w ≠ none →
      ∃ v, value (accept st) w = some v ∧
        (history (step k) t (core pow18 pr ctx cap (choose st)) w).1 = .inr (some v))
    (yes : value (OracleProgram.bind pre check) w ≠ none) :
    ∃ v, value (accept (answer pre w)) w = some v ∧
      (history (step k) cap (program pow18 pr ctx cap pre choose) w).1 = .inr (some v) := by
  rw [result] at yes
  obtain ⟨v,ok,hit⟩ := pass (answer pre w) yes
  rw [WhirHonestOuterRun.reindex pow18 pr ctx cap t] at hit
  exact ⟨v,ok,WhirHonestOuterRun.lift pow18 pr ctx t pre choose w v cap room hit⟩

def innerRaw (z : WhirHonestQuerySchedule.Job u × World)
    (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) :
    OracleProgram.Program (Option (Result u.base.k)) :=
  WhirHonestQueryRule.raw u z rs

def selectedRaw (st : State) : OracleProgram.Program (Option (Result u.base.k)) :=
  innerRaw u (WhirHonestQueryPhases.read u recipes space fields st.1) st.2

def Matched (w : World) :=
  let _ := u.base.nz
  let pre := collectState u recipes space aux l fields
  let sel := select u recipes space fields posL posR
  ∃ v, value (selectedRaw u recipes space fields (answer pre w)) w = some v ∧
    (history (step u.base.k) u.base.budget
      (program u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel) w).1 = .inr (some v)

private theorem recover (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr)
    (w : World) (ok : Finished q c w) :
    let _ := c.nz
    ∃ v : Result c.k, value (raw c) w = some v ∧
      (history (step c.k) q (core c.pow18 c.d c.ctx c.budget (WhirHonestAdaptiveWire.wire c hl hr)) w).1 =
        .inr (some v) :=
  ok hl hr

private theorem selected (z : WhirHonestQuerySchedule.Job u × World)
    (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) (w : World)
    (ok : Finished q (compiled (WhirHonestQueryState.finish u z rs)) w) :
    let _ := u.base.nz
    ∃ v : Result u.base.k, value (innerRaw u z rs) w = some v ∧
      (history (step u.base.k) q (core u.base.pow18 u.base.d u.base.ctx u.base.budget
        (WhirHonestAdaptiveWire.pick u posL posR z rs)) w).1 = .inr (some v) :=
  recover q (compiled (WhirHonestQueryState.finish u z rs)) posL posR w ok

private theorem assemble (w : World) (t : ℕ) (check : State → OracleProgram.Program (Option Unit))
    (le : cost (collectState u recipes space aux l fields) w + t ≤ u.base.budget)
    (yes : value (OracleProgram.bind (collectState u recipes space aux l fields) check) w ≠ none)
    (pass : ∀ st, value (check st) w ≠ none →
      Finished t (compiled (decode u recipes space fields st)) w) :
    Matched u recipes space aux l fields posL posR w := by
  let _ := u.base.nz
  exact compose u.base.pow18 u.base.d u.base.ctx t u.base.budget
    (collectState u recipes space aux l fields) (select u recipes space fields posL posR)
    (selectedRaw u recipes space fields) check w le
    (fun st h => selected t u posL posR (WhirHonestQueryPhases.read u recipes space fields st.1) st.2 w (pass st h)) yes

theorem transfer (w : World)
    (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    Matched (changeFixed (limit u l) u) recipes (room (limit u l) u recipes space)
      aux l fields posL posR w := by
  let _ := u.base.nz
  let cap := limit u l
  let v := changeFixed cap u
  let r := room cap u recipes space
  let pre := collectState v recipes r aux l fields
  let check := fun st : State => verify u (WhirHonestQueryPhases.read u recipes space fields st.1) st.2
  have eq : pre = collectState u recipes space aux l fields := samePrefix cap u recipes space aux l fields
  have yes : value (OracleProgram.bind pre check) w ≠ none := by
    rw [eq]
    unfold verifier at ok
    split at ok
    · exact ok
    · exact (ok rfl).elim
  have le : cost pre w + u.base.budget ≤ cap := by
    rw [eq]
    exact Nat.add_le_add_right (WhirHonestOuterCost.collector l w u recipes space aux fields) _
  exact assemble v recipes r aux l fields posL posR w u.base.budget check le yes
    (fun st => atState cap u recipes space fields st (Nat.le_add_left _ _) w)

end
end FormalProof4FHE.HasteBoots.WhirHonestWireRun
