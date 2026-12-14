module
public import FormalProof4FHE.HasteBoots.WhirMainWire

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirWirePrelude
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirForkExecution (Check Passed next split returned)
open WhirLookupRegistration (Setup Prelude parent rawBefore before released)
open WhirAuxFork (Parent)
open WhirStageReader (Spec stages Package)
open WhirForkVerifier (Wire Output)
open WhirCausalVerifier (program)
open WhirLocalMachine (enforce)
open WhirLiftTerminal (jobs)
open WhirRepresentative (step)
open WhirSharedMachine (history)
noncomputable section

variable {br ks : Setup} {n m k index pl pk rl rr : ℕ}
    (pr : Digest) (fuel attempts : ℕ) (mode : Prelude br ks index k)
    (check : Parent → Check Unit)

/-- After constructing the parent, run both main openings before releasing
the prelude. Any gate on this prelude sees the extended request log. -/
def extend : Prelude br ks index k :=
  { mode with
    finish := fun st l x r y =>
      next (mode.finish st l x r y) fun fin =>
      next (check (parent br ks st l r fin)) fun _ =>
        .pure (some fin) }

theorem ran {w : World} {obs : List Observation} {a : Parent} {b : WhirMultiplicity.Body k}
    (ok : Passed w obs (rawBefore pr fuel attempts br ks (extend mode check)) (a,b)) :
    Passed w obs (check a) () := by
  obtain ⟨⟨st,l⟩,_,rest⟩ := split ok
  obtain ⟨x,_,rest⟩ := split rest
  obtain ⟨r,_,rest⟩ := split rest
  obtain ⟨y,_,rest⟩ := split rest
  obtain ⟨o,done,ret⟩ := split rest
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (returned ret)
  obtain ⟨fin,_,rest⟩ := split done
  obtain ⟨_,run,eq⟩ := split rest
  obtain rfl := returned eq
  exact run

variable (l : Spec pl rl) (z : Spec pk rr) (packets : Parent → Package l z br ks n m k)
    (pow18 : Bool) [NeZero k] (q : ℕ) (ctx : Digest)

def localMode :=
  enforce pr fuel attempts (WhirStageAudit.audit l z pr fuel attempts
    (WhirMuGate.audit l z pr fuel attempts (extend mode check) packets) packets)
    (jobs (stages l z packets))

def machine :=
  program pow18 pr q fuel attempts (localMode pr fuel attempts mode check l z packets)
    (stages l z packets) ctx

theorem accepted {u : World} (a : Parent) (p : Wire k) (o : Output k)
    (hit : (history (step k) q
      (machine pr fuel attempts mode check l z packets pow18 q ctx) u).1 =
      .inr (some (a,p,o))) :
    Passed u (history (step k) q
      (machine pr fuel attempts mode check l z packets pow18 q ctx) u).2 (check a) () := by
  unfold machine program WhirMachineTransfer.original at hit
  have boot := (WhirForkVerifier.segment pr _ q _ fuel _ u a p o hit).1
  unfold WhirMultiplicity.prepare at boot
  obtain ⟨⟨x,b⟩,ok,ret⟩ := split boot
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (returned ret)
  exact ran pr fuel attempts mode check (released pr fuel attempts br ks _ ok).2

end
end FormalProof4FHE.HasteBoots.WhirWirePrelude
