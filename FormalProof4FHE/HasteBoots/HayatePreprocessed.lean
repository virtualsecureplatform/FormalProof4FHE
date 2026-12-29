module
public import FormalProof4FHE.HasteBoots.HayateKeyMatch

@[expose] public section
/-!
# A driver initialized from the public evaluation key

The setup is computed in the same experiment as the proof. The
driver starts with no prover-specified setup bytes. After the
prefix the proof commands can read the result but cannot change it.
-/
namespace FormalProof4FHE.HasteBoots.HayatePreprocessed

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open OracleProgram (Program)
open HayateProfileBytes (app)
open HayatePreprocess (Setup program cost prepare)
open HayateHashProgram (Loaded)
open HayateHashDriver (Store)
open HayateCommands (Mode Driver verifier)
open HayateCommandRun (begin)
open HayateDriverMap (mode)
open HayateProfileResult (trusted)
open HayateReference (finish)
open HayateXofReader (run)
open HayateArchive (cache)
open HayateDigestLog (logged)
open HayateStatementWords (Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 24500

abbrev State (S : Type) := Store Setup S

variable {S Z : Type} (p : Protocol16BlowupProfile) (pk : Key) (d : Setup → Driver S)

def driver := HayateHashDriver.driver d (cost p)

def wire (z : State S) : Input :=
  match z.1 with
  | .pure a => a.1.public a.2
  | _ => []

def read : Option (Mode (State S)) → Option Setup
  | some (.ready _ (.pure a,_)) => some a
  | _ => none

def load (z : Digest × S) : Digest × State S := (z.1,program p pk,z.2)

def init (f : Z → Digest × S) : Z → Digest × State S := load p pk ∘ f

variable (m : ℕ) (w : World) (z : Digest × S) (steps : ℕ) (limit : 1830 ≤ m)

def actual :=
  HayateArchive.result (verifier m (driver p d)) w (begin app (load p pk z)) (cost p+steps)

theorem supplied {u : Option (Mode (State S))} {a : Setup} (ok : read u = some a) :
    trusted wire u = a.1.public a.2 := by
  rcases u with _|(⟨_,⟨_|_|_|_,_⟩⟩|_) <;> try contradiction
  exact congrArg (fun b : Setup => b.1.public b.2) (Option.some.inj ok)

include limit
theorem loaded :
    Loaded w (program p pk) (logged (cache (actual p pk d m w z steps).2)) :=
  (HayateHashDriver.loaded d (cost p) m w (HayateFlow.start app z.1) z.2
    (program p pk) steps (HayatePreprocess.fits p pk w limit) (HayatePreprocess.count p pk w)).2

theorem run_eq :
    (actual p pk d m w z steps).1 =
      (run (verifier m (d (prepare p pk w))) w (begin app z) steps).map
        (mode (Prod.mk (.pure (prepare p pk w)))) := by
  unfold actual
  rw [HayateArchive.value,← HayatePreprocess.result]
  exact HayateHashDriver.full d (cost p) m w (HayateFlow.start app z.1) z.2
    (program p pk) steps (HayatePreprocess.fits p pk w limit) (HayatePreprocess.count p pk w)

theorem snapshot (verify : State S → Prop)
    (pass : finish verify (actual p pk d m w z steps).1) :
    read (actual p pk d m w z steps).1 = some (prepare p pk w) := by
  rw [run_eq p pk d m w z steps limit] at pass ⊢
  generalize run (verifier m (d (prepare p pk w))) w (begin app z) steps = last at pass ⊢
  rcases last with _|(_|_) <;> first | rfl | exact False.elim pass

theorem accepts (verify : S → Prop) :
    finish (fun data => verify data.2) (actual p pk d m w z steps).1 ↔
      finish verify (run (verifier m (d (prepare p pk w))) w (begin app z) steps) := by
  rw [run_eq p pk d m w z steps limit]
  rcases run (verifier m (d (prepare p pk w))) w (begin app z) steps with _|(_|_) <;> rfl

end
end FormalProof4FHE.HasteBoots.HayatePreprocessed
