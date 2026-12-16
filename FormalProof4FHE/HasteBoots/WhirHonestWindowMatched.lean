module
public import FormalProof4FHE.HasteBoots.WhirHonestWindowOutput
import all FormalProof4FHE.HasteBoots.WhirHonestWireRun

@[expose] public section
/-! Recover the original suffix length after enlarging the history. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWindowMatched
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

def Fits (b : ℕ) (w : World) :=
  let _ := u.base.nz
  let pre := collectState u recipes space aux l fields
  let sel := select u recipes space fields posL posR
  WhirHonestWindowScalar.Fits pre u.base.budget b (step u.base.k)
    (program u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel) w

private theorem compose {X : Type} {br ks : WhirLookupRegistration.Setup} {index n m k : ℕ} [NeZero k]
    (pow18 : Bool) (pr ctx : Digest) (t cap : ℕ) (pre : OracleProgram.Program X)
    (choose : X → Selection br ks index n m k)
    (accept : X → OracleProgram.Program (Option (Result k)))
    (check : X → OracleProgram.Program (Option Unit)) (w : World)
    (pass : ∀ st, value (check st) w ≠ none →
      ∃ v, value (accept st) w = some v ∧
        (history (step k) t (core pow18 pr ctx cap (choose st)) w).1 = .inr (some v))
    (yes : value (OracleProgram.bind pre check) w ≠ none) :
    WhirHonestWindowScalar.Fits pre cap t (step k) (program pow18 pr ctx cap pre choose) w := by
  rw [result] at yes
  obtain ⟨_,_,hit⟩ := pass (answer pre w) yes
  exact .inr (WhirHonestWindowTrials.suffix pre cap t
    (fun x => core pow18 pr ctx cap (choose x)) w
    (((WhirPrefixCongruence.done t _).mp hit).1))

private theorem assemble (w : World) (t : ℕ) (check : State → OracleProgram.Program (Option Unit))
    (yes : value (OracleProgram.bind (collectState u recipes space aux l fields) check) w ≠ none)
    (pass : ∀ st, value (check st) w ≠ none →
      Finished t (compiled (decode u recipes space fields st)) w) :
    Fits u recipes space aux l fields posL posR t w := by
  let _ := u.base.nz
  exact compose u.base.pow18 u.base.d u.base.ctx t u.base.budget
    (collectState u recipes space aux l fields) (select u recipes space fields posL posR)
    (selectedRaw u recipes space fields) check w
    (fun st h => selected t u posL posR (WhirHonestQueryPhases.read u recipes space fields st.1) st.2 w (pass st h)) yes

theorem transfer (w : World)
    (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    Fits (changeFixed (limit u l) u) recipes (room (limit u l) u recipes space)
      aux l fields posL posR u.base.budget w := by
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
  exact assemble v recipes r aux l fields posL posR w u.base.budget check yes
    (fun st => atState cap u recipes space fields st (Nat.le_add_left _ _) w)


theorem groups (hq : u.base.budget ≤ 2^46) (w : World)
    (matched : Matched u recipes space aux l fields posL posR w) :
    u.base.gl ≤ 2^64 ∧ u.base.gr ≤ 2^64 := by
  let _ := u.base.nz
  obtain ⟨⟨a,p,o⟩,_,hit⟩ := matched
  have h := (WhirHonestAdaptiveReceipts.state u recipes space aux l fields posL posR w a p o hit).2
  constructor <;> omega

end
end FormalProof4FHE.HasteBoots.WhirHonestWindowMatched
