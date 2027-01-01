module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceExceptionReview

@[expose] public section
/-! Construct a single adaptive verifier for every measured output and public setup. It can report a sampling exception or a failed verification claim. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateDesign (Setup)
open InputIndexedOracle (World law)
open HayateAverage (mean)
open HayateWave (mass cut)
open MeasureTheory
open HayateRustCalls (Value)
open TranscriptFrame (lengthLimit)
open ByteOracle.Xof (Long Output risk oracle)
open ByteOracle.Xof.Deferred.Packed (Suite wrong)
open ByteOracle.Xof.Deferred.Packed.Adaptive
open scoped Classical
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

variable {L n k : ℕ} {α S D E R : Type} {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k}
    {cfg : Suite l r} {key : Setup → HayateStatementWords.Key} {obj : Setup → Bool → Value α}
    {program : Setup → Output L R → Drivers L α D E}
open ByteOracle.Xof.Deferred.Packed
open Submission (full full_limit)
open ByteOracle.Xof (Event table)
open Inventory (Labels derive load)
open Wire.Replay.Single.Xof (hash)
open Filter
variable {event : Event full R} {a : Setup} {w : World} {pk : HayateStatementWords.Key}

open Wire (Bytes)
open ByteOracle (Outer on_outer)
open ByteOracle renaming outer → outerKey
open ByteOracle.Xof (response)
open HayateCallList (effective)
open HayateFramed (adjacent)
open HayateProfiles renaming Tape → DrawTape
open HayateQuantumFold (scalar)
open HayateRustAccess (page)
open HayateWide (Reads)
variable {xs ys : List Bytes} {x y : Bytes} {log : CallLog α}


namespace Game

/-- Only the roots are supplied to the executable caller. The list
of digest inputs is retained separately to reconstruct the receipt. -/
def Examined (cfg : Suite l r) (obj : Setup → Bool → Value α)
    (a : Setup) (pk : HayateStatementWords.Key) (w : World) (ctx : Contexts)
    (run : VerifierRun α) :=
  ∃ log, (run (ctx.roots a w pk)).Gives w (some log) log.charge ∧
    log.Reviewed cfg obj ctx a pk w

def Screened (cfg : Suite l r) (key : Setup → HayateStatementWords.Key)
    (obj : Setup → Bool → Value α) (event : Event full R) :=
  ∀ a z y, (∃ w, derive (hash w) a = y ∧ event a w z) →
    ∃ run : VerifierRun α, ∀ w, derive (hash w) a = y → event a w z →
      Examined cfg obj a (key a) w y.bank run

namespace Screened

def verify (cfg : Suite l r) (obj : Setup → Bool → Value α)
    (a : Setup) (pk : HayateStatementWords.Key) (runner : Labels → VerifierRun α) :
    Program full (Option (Report full l r)) :=
  (load a).bind fun y =>
  (prepare full a pk y.bank.rotation y.bank.switching).bind fun keys =>
    thenSome (runner y keys.1) (CallLog.screen cfg obj a keys.2)

def checks (cfg : Suite l r) (key : Setup → HayateStatementWords.Key)
    (obj : Setup → Bool → Value α) (plan : Setup → Output full R → Labels → VerifierRun α) :
    After.Readers full R l r :=
  fun d u a _ z =>
    ((verify cfg obj a (key a) (plan a z)).map fun x => x.getD (After.emptyReport full l r)) d u

theorem result {runner : Labels → VerifierRun α}
    (pass : Examined cfg obj a pk w (derive (hash w) a).bank (runner (derive (hash w) a))) :
    ∃ report, (verify cfg obj a pk runner).Gives w (some report) (2^40) ∧
      After.exposed cfg pk a (table full w) report := by
  obtain ⟨log,run,report,n,audited,seen,room⟩ := pass
  let y := derive (hash w) a
  have keys : (prepare full a pk y.bank.rotation y.bank.switching).Gives w
      (y.bank.roots a w pk,CallLog.prefixQueries y.bank a pk w) 2113565 :=
    prepare_ok (Range.public_keys _ _ _ _)
  refine ⟨report,?_,seen⟩
  rw [Nat.add_assoc,Nat.add_assoc] at room
  unfold verify
  refine Program.Gives.weaken ?_ room
  apply (Inventory.load_ok a w full).bind
  apply keys.bind
  exact then_ok run audited

variable (proof : Screened cfg key obj event)
include proof

theorem compile :
    ∃ plan : Setup → Output full R → Labels → VerifierRun α,
      ∀ a w z, event a w z → ∀ᶠ j in atTop, After.test cfg key
        (checks cfg key obj plan j (Wire.Replay.Single.Xof.suffix full j w))
          a (Wire.Replay.Single.Xof.extra w) (table full w) z := by
  have select : ∀ a z y, ∃ run : VerifierRun α, ∀ w, derive (hash w) a = y → event a w z →
      Examined cfg obj a (key a) w y.bank run := by
    intro a z y
    by_cases wins : ∃ w, derive (hash w) a = y ∧ event a w z
    · exact proof a z y wins
    exact ⟨fun _ => Program.done none,fun w eq h => (wins ⟨w,eq,h⟩).elim⟩
  let plan := fun a z y => (select a z y).choose
  refine ⟨plan,?_⟩
  intro a w z win
  have pass := (select a z _).choose_spec w rfl win
  obtain ⟨report,read,seen⟩ := result (runner := plan a z) pass
  let total := fun x : Option (Report full l r) => x.getD (After.emptyReport full l r)
  filter_upwards [read.map total] with d success
  refine ⟨success.2,?_⟩
  change After.exposed cfg (key a) a (table full w)
    ((((verify cfg obj a (key a) (plan a z)).map total).eval w d).result (table full w))
  rw [success.1]
  exact seen

end Screened
end Game

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
