module
public import FormalProof4FHE.HasteBoots.HayateOnlineResult

@[expose] public section
/-!
# Initializing the transcript with the first hash reply

The first step creates the cursor and resumes the preprocessing
program with the same digest. After that step the recorded run
agrees with the reference run whose caller used the correct digest.
The initial cursor is never consulted.
-/
namespace FormalProof4FHE.HasteBoots.HayateFirstHash

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open OracleProgram (Program)
open HayateFlow (start)
open HayateCommands (Mode Driver get)
open HayateReaderProgram (Step atStep machine)
open HayateXofReader (run Verifier)
open HayateArchive (result value book)
open HayateHashDriver (Store driver)
open HayatePrefetch (read read_hash)
open HayateOracleSetup (hash)
open HayateWire (contents)
open HayateByteDomain (bounded)
open scoped Classical
noncomputable section
set_option maxHeartbeats 990000
set_option maxRecDepth 19000

variable {A S : Type} (m : ℕ) (app : Input) (d : A → Driver S) (cost : ℕ)

def first : Mode (Store A S) → Step m (Mode (Store A S))
  | .ready _ (.hash x f,s) =>
    if HayateDomains.challenge x then .pure none
    else get m x 64 fun b => .ready (start app (read b)) (f (read b),s)
  | _ => .pure none

def program : HayateReaderProgram.Program m (Mode (Store A S))
  | 0 => first m app
  | j+1 => HayateCommands.program m (driver d cost) (j+1)

def verifier := machine (program m app d cost)

def init (p : Program A) (s : S) := HayateHashDriver.start p (start app (fun _ => 0)) s

variable (w : World) (x : Input) (f : Digest → Program A) (s : S)
    (short : x.length ≤ m) (plain : ¬ HayateDomains.challenge x)

local notation "actual" => verifier m app d cost
local notation "reference" => HayateCommands.verifier m (driver d cost)
local notation "initial" => init app (Program.hash x f) s
local notation "canonical" => HayateHashDriver.start (Program.hash x f) (start app (hash w x)) s

include short plain

theorem begin_eq :
    run actual w initial 1 = run reference w canonical 1 ∧
    Verifier.ask actual 0 initial = Verifier.ask reference 0 canonical := by
  have eq : contents (bounded x short) = x := List.ofFn_get _
  change (atStep (program m app d cost) 0 initial).execute w =
    (atStep (HayateCommands.program m (driver d cost)) 0 canonical).execute w ∧
    (atStep (program m app d cost) 0 initial).ask =
      (atStep (HayateCommands.program m (driver d cost)) 0 canonical).ask
  simp only [atStep,program,first,init,HayateHashDriver.start,HayateCommands.program,
    driver,plain,not_false_eq_true,↓reduceDIte,↓reduceIte,HayateCommands.command,HayateCommands.get,short,
    HayateReaderProgram.fixed,eq,Function.comp_apply,read_hash,Step.ask,and_self]

theorem equal (j : ℕ) :
    result actual w initial (j+1) = result reference w canonical (j+1) := by
  induction j with
  | zero =>
    obtain ⟨a,b⟩ := begin_eq m app d cost w x f s short plain
    refine Prod.ext ?_ ?_
    · rw [value,value,a]
    change book actual w initial (0+1) = book reference w canonical (0+1)
    rw [HayateArchive.next,HayateArchive.next,run,run,b]
    rfl
  | succ j ih =>
    have next (u : Option (Mode (Store A S))) :
        atStep (program m app d cost) (j+1) u =
          atStep (HayateCommands.program m (driver d cost)) (j+1) u := by
      cases u <;> rfl
    simp only [result,run] at ih ⊢
    rw [ih]
    simp only [HayateArchive.capture,verifier,HayateCommands.verifier,machine,next]

end
end FormalProof4FHE.HasteBoots.HayateFirstHash
