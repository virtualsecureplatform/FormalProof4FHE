module
public import FormalProof4FHE.HasteBoots.HayateMetered
public import FormalProof4FHE.HasteBoots.HayateSuffixCapture

@[expose] public section
/-!
# Recovering the counter from the proof record

The metered and ordinary records agree at every proof step,
including unfinished or failed executions. A pending receipt
has been reserved but is absent from the retained record.
-/
namespace FormalProof4FHE.HasteBoots.HayateMeterBook

open InputIndexedOracle (World)
open HayateStatementWords (Key)
open HayatePreprocess (cost prepare Setup)
open HayatePublicStart (verifier start run)
open HayateProfileBytes (app)
open HayateCommands (Driver Mode)
open HayateCommandRun (begin)
open HayateMetered (driver)
open HayateSuffixCapture (trim)
open HayateQueryEvents (Within)
open HayateQueryLog (count)
open HayateReference (finish)
open HayatePreprocessed (State)
open HayateArchive (Book book)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 23500

variable {S Z : Type} (m : ℕ) (p : Protocol16BlowupProfile) (pk : Key)
    (d : Setup → Driver S) (w : World) (s : S) (steps : ℕ) (limit : 1830 ≤ m)

local notation "hdr" => HayatePublicStart.id p w
local notation "proof" => HayateCommands.verifier m (d (prepare p pk w))
local notation "root" => verifier m p d
local notation "beginAt" => begin app (hdr,s)
local notation "setup" => prepare p pk w

abbrev Log (m : ℕ) (S : Type) := HayateArchive.State m (Option (Mode (State S)))

def tag (n : ℕ) : Mode (State S) → Mode (State (ℕ × S))
  | .ready c (a,x) => .ready c (a,n,x)
  | .pending c b i r (a,x) => .pending c b i r (a,n+1,x)

def update {m : ℕ} (z : Log m S) : Log m (ℕ × S) :=
  (z.1.map (tag z.2.length),z.2)

local notation "log" => trim (cost p) (run m p pk d w s steps)
local notation "measured" => trim (cost p) (run m p pk (driver d) w (0,s) steps)

include limit

theorem suffix : (log).2 = book proof w beginAt steps := by
  change (run m p pk d w s steps).2.drop (cost p) = _
  rw [HayatePublicTrace.split m p pk d w s steps limit]
  conv => lhs; arg 1; rw [← HayatePublicTrace.count m p pk d w s limit]
  rw [List.drop_left]

theorem same : measured = update (log) := by
  apply Prod.ext
  · change (run m p pk (driver d) w (0,s) steps).1 =
      (run m p pk d w s steps).1.map (tag (log).2.length)
    rw [suffix m p pk d w s steps limit,
      HayatePublicStart.equal m p pk d w s steps limit,
      HayatePublicStart.equal m p pk (driver d) w (0,s) steps limit,
      HayatePreprocessed.run_eq p pk d m w (hdr,s) steps limit,
      HayatePreprocessed.run_eq p pk (driver d) m w (hdr,0,s) steps limit]
    have h : HayateXofReader.run (HayateCommands.verifier m (driver d setup)) w
        (begin app (hdr,0,s)) steps = (HayateXofReader.run proof w beginAt steps).map
          (HayateMeter.tag (count proof w beginAt steps)) :=
      HayateMeterRun.state m w (d setup) beginAt steps
    rw [h]
    rcases HayateXofReader.run proof w beginAt steps with _|(_|_) <;> rfl
  change (measured).2 = (log).2
  rw [suffix m p pk d w s steps limit,suffix m p pk (driver d) w (0,s) steps limit]
  exact HayateMeterRun.log m w (d setup) beginAt steps

end
end FormalProof4FHE.HasteBoots.HayateMeterBook
