module
public import FormalProof4FHE.HasteBoots.WhirHonestMeasuredOutput
import all FormalProof4FHE.HasteBoots.WhirHonestWireRun

@[expose] public section
/-! Count the collector and the selected primary verifier on the accepted history. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPrimaryRun
open WhirHonestWireRun (Finished selected selectedRaw atState Matched)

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
open WhirHonestWireIndex (room changeFixed)
open WhirHonestQueryPhases (read)
open WhirHonestQueryState (State)
open InputIndexedOracle NativeTranscript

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

open WhirHonestAdaptivePlan (charge)
open WhirHonestWindowMatched (Fits)

def lengthAt (w : World) :=
  let _ := u.base.nz
  cost (program u.base.pow18 u.base.d u.base.ctx u.base.budget
    (collectState u recipes space aux l fields) (select u recipes space fields posL posR)) w

def FitsAt (cap : ℕ) (w : World) :=
  ∀ hl hr, lengthAt (changeFixed cap u) recipes (room cap u recipes space)
    aux l fields hl hr w ≤ cap

theorem necessary (w : World) (matchRun : Matched u recipes space aux l fields posL posR w) :
    lengthAt u recipes space aux l fields posL posR w ≤ u.base.budget := by
  obtain ⟨_,_,hit⟩ := matchRun
  exact ((WhirPrefixCongruence.done _ _).mp hit).1

theorem measured (cap : ℕ) (le : u.base.budget ≤ cap) (w : World)
    (ok : value (verifier u recipes space aux l fields) w ≠ none)
    (small : cost (verifier u recipes space aux l fields) w ≤ cap) :
    FitsAt u recipes space aux l fields cap w := by
  intro hl hr
  exact necessary (changeFixed cap u) recipes (room cap u recipes space) aux l fields hl hr w
    (WhirHonestMeasuredRun.transfer u recipes space aux l fields hl hr cap le w small ok).2.2

theorem staticBound (w : World) (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    FitsAt u recipes space aux l fields (limit u l) w := by
  intro hl hr
  exact necessary (changeFixed (limit u l) u) recipes (room (limit u l) u recipes space) aux l fields hl hr w
    (WhirHonestWireRun.transfer u recipes space aux l fields hl hr w ok)

private theorem compose {X : Type} {br ks : WhirLookupRegistration.Setup} {index n m k : ℕ} [NeZero k]
    (pow18 : Bool) (pr ctx : Digest) (t cap : ℕ) (pre : OracleProgram.Program X)
    (choose : X → Selection br ks index n m k)
    (accept : X → OracleProgram.Program (Option (Result k)))
    (check : X → OracleProgram.Program (Option Unit)) (w : World)
    (pass : ∀ st, value (check st) w ≠ none →
      ∃ v, value (accept st) w = some v ∧
        (history (step k) t (core pow18 pr ctx cap (choose st)) w).1 = .inr (some v))
    (small : cost (program pow18 pr ctx cap pre choose) w ≤ cap)
    (yes : value (OracleProgram.bind pre check) w ≠ none) :
    cost pre w ≤ cap ∧
    WhirHonestWindowScalar.Fits pre cap t (step k) (program pow18 pr ctx cap pre choose) w ∧
    ∃ v, value (accept (answer pre w)) w = some v ∧
      (history (step k) cap (program pow18 pr ctx cap pre choose) w).1 = .inr (some v) := by
  rw [result] at yes
  have bound := small
  unfold program at bound
  rw [charge] at bound
  obtain ⟨v,raw,hit⟩ := pass (answer pre w) yes
  have run := (WhirPrefixCongruence.done t _).mp hit
  refine ⟨(Nat.le_add_right _ _).trans bound, .inr (WhirHonestWindowTrials.suffix pre cap t
    (fun x => core pow18 pr ctx cap (choose x)) w run.1),v,raw,?_⟩
  rw [WhirPrefixCongruence.done]
  let f := fun x => core pow18 pr ctx cap (choose x)
  change cost (OracleProgram.bind pre f) w ≤ cap ∧ value (OracleProgram.bind pre f) w = some v
  rw [result]
  exact ⟨small,run.2⟩

private theorem assemble (w : World) (t : ℕ) (check : State → OracleProgram.Program (Option Unit))
    (small : lengthAt u recipes space aux l fields posL posR w ≤ u.base.budget)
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
    small yes

theorem transfer (cap : ℕ) (le : u.base.budget ≤ cap) (w : World)
    (small : FitsAt u recipes space aux l fields cap w)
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
  have yes : value (OracleProgram.bind pre check) w ≠ none := by
    rw [eq]
    unfold verifier at ok
    split at ok
    · exact ok
    · exact (ok rfl).elim
  exact assemble v recipes r aux l fields posL posR w u.base.budget check
    (small posL posR) yes (fun st => atState cap u recipes space fields st le w)

theorem collected (cap : ℕ) (w : World)
    (small : cost (collectState u recipes space aux l fields) w + u.base.budget ≤ cap)
    (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    FitsAt u recipes space aux l fields cap w := by
  intro hl hr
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
  have le := (Nat.le_add_left _ _).trans small
  have enough : cost pre w + u.base.budget ≤ cap := by rw [eq]; exact small
  exact necessary v recipes r aux l fields hl hr w
    (WhirHonestWireRun.assemble v recipes r aux l fields hl hr w u.base.budget check enough yes
      (fun st => atState cap u recipes space fields st le w))

theorem exactReplay (cap : ℕ) (le : u.base.budget ≤ cap) (w : World)
    (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    FitsAt u recipes space aux l fields cap w ↔
      ∀ hl hr, Matched (changeFixed cap u) recipes (room cap u recipes space)
        aux l fields hl hr w :=
  ⟨fun h hl hr => (transfer u recipes space aux l fields hl hr cap le w h ok).2.2,
    fun h hl hr => necessary (changeFixed cap u) recipes (room cap u recipes space)
      aux l fields hl hr w (h hl hr)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestPrimaryRun
