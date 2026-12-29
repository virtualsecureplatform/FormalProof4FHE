module
public import FormalProof4FHE.HasteBoots.HayateSetupTrace

@[expose] public section
/-!
# The preprocessing and proof phases of the public verifier

The entire setup is computed before the first proof command.
The recorded prefix contains the program's precise trace, even
when distinct positions ask the same address. The suffix is
the ordinary proof driver's own record with the computed setup.
-/
namespace FormalProof4FHE.HasteBoots.HayatePublicTrace

open InputIndexedOracle (World)
open HayateStatementWords (Key)
open HayatePreprocess (program cost prepare Setup)
open HayateHashProgram (trace Loaded)
open HayatePublicStart (verifier start run)
open HayateSetupTrace (entry)
open HayateProfileBytes (app)
open HayateDigestLog (asked)
open HayateCommands (Driver)
open HayateCommandRun (begin)
open HayateArchive (book)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 23500

variable {S : Type} (m : ℕ) (p : Protocol16BlowupProfile) (pk : Key)
    (d : Setup → Driver S) (w : World) (s : S) (steps : ℕ) (limit : 1830 ≤ m)

local notation "hdr" => HayatePublicStart.id p w
local notation "cursor" => HayateFlow.start app hdr
local notation "proof" => HayateCommands.verifier m (d (prepare p pk w))
local notation "prefixBook" => book (verifier m p d) w (start p pk s) (cost p)

include limit

theorem exact :
    (prefixBook).map entry = trace w (program p pk) := by
  change (run m p pk d w s 0).2.map entry = _
  rw [HayatePublicStart.equal m p pk d w s 0 limit]
  exact HayateSetupTrace.complete d (cost p) m w cursor s (program p pk)
    (HayatePreprocess.fits p pk w limit) (HayatePreprocess.count p pk w)

theorem count : (prefixBook).length = cost p := by
  have h := congrArg List.length (exact m p pk d w s limit)
  rwa [List.length_map,HayatePreprocess.count] at h

theorem loaded :
    Loaded w (program p pk) (asked (verifier m p d) w (start p pk s) (cost p)) := by
  have h := HayatePreprocessed.loaded p pk d m w (hdr,s) 0 limit
  rw [← HayatePublicStart.equal m p pk d w s 0 limit] at h
  intro e he
  have got := h e he
  cases e with
  | hash x y =>
    exact (HayateDigestLog.recorded (verifier m p d) w (start p pk s) (cost p) got).2
  | start | output => exact False.elim got

theorem split :
    (run m p pk d w s steps).2 = prefixBook ++ book proof w (begin app (hdr,s)) steps := by
  change (run m p pk d w s steps).2 = (run m p pk d w s 0).2 ++ _
  rw [HayatePublicStart.equal m p pk d w s steps limit,
    HayatePublicStart.equal m p pk d w s 0 limit,← HayatePreprocess.result p pk w]
  exact HayateSetupTrace.split d (cost p) m w cursor s (program p pk)
    (HayatePreprocess.fits p pk w limit) (HayatePreprocess.count p pk w) steps

theorem accepts (verify : S → Prop) :
    HayateReference.finish (fun data => verify data.2) (run m p pk d w s steps).1 ↔
      HayateReference.finish verify (HayateXofReader.run proof w (begin app (hdr,s)) steps) := by
  rw [HayatePublicStart.equal m p pk d w s steps limit]
  exact HayatePreprocessed.accepts p pk d m w (hdr,s) steps limit verify

end
end FormalProof4FHE.HasteBoots.HayatePublicTrace
