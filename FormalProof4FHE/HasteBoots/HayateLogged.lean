module
public import FormalProof4FHE.HasteBoots.HayateRequests
public import FormalProof4FHE.HasteBoots.HayateTerminal

@[expose] public section
/-!
# Registered transcripts with a shared terminal hash log

A visible output records the requests, the claim, the two opening
packets and the hash log. In a completed transcript the registration
must work for each collision-free extension of that log. It may
use the received words on that extension. This condition involves
the displayed phase data, public linear maps and verifier checks.
It does not ask for a valid circuit witness.
-/
namespace FormalProof4FHE.HasteBoots.HayateLogged

open InputIndexedOracle (Input)
open HayateProfiles (Tape)
open HayateRole (Role)
open HayateExecution (bill)
open HayateRolePrefix (Seen)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateCommitted (Packet matched response)
open HayateRequests (Reader)
open HayateExceptions (loss)
open HayateSide (Visible Space)
open HayateDatabase (cache)
open HayateConsistency (Log seen)
open HayateAuthenticated (Main Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

structure Record (χ : Type) (prof : Protocol16BlowupProfile) (r k : ℕ) [DecidableEq χ] where
  claim : Claim k
  main : Main prof r
  key : Key prof k
  log : Log χ
  cap : (loggedCells log).card ≤ 2^65

variable {D V P X Y χ B : Type} [DecidableEq D] {r d g j n k : ℕ}
    {bs xs ys : List Bool} {goal : Claim k → Prop}
    {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {u : Seen v} (rdr : Reader D V u) (cert : Certificate h)
    (f : D → Tape) (z : V) (old : Cache) (packet : Packet d r bs) (claim : Claim k)

def admitted := ∃ w, let t := rdr.raw f z
  let out := response (v w) t packet old
  rdr.displayed f z old w ∧ (v w).accepts out ∧ matched (v w) t packet ∧ cert.verified w out claim

variable (enc : χ ↪ Input) (a : Reader D (Visible χ B) u) (s : Space χ B)

theorem recovered (free : s.2.CollisionFree) (clean : ¬ loss enc a.tests f s)
    (safe : ¬ packet.loss (cache enc s.2))
    (ok : admitted a cert f s.1 (cache enc s.2) packet claim) : goal claim := by
  obtain ⟨w,shown,pass,agree,checks⟩ := ok
  let out := (v w).play.run (a.raw f s.1)
  have link : (v w).linked out := HayateCommitted.linked _ _ _ agree
  have success := HayateCommitted.accepts _ _ _ _ agree safe pass
  exact h.recover w out claim (cert.registered w out claim link checks)
    ((v w).recover out (Reader.safe f enc a s free clean shown) (a.runs f s.1 w) link success)

end
end FormalProof4FHE.HasteBoots.HayateLogged
