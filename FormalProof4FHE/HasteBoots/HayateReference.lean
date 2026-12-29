module
public import FormalProof4FHE.HasteBoots.HayateInspected

@[expose] public section
/-!
# The native command model needs no supplied chronology or read bound

Commands preserve the trajectory when the verifier keeps a
private record for its final check. A finished run is ready at
a command boundary. It may have issued additional requests on
a retry path.
-/
namespace FormalProof4FHE.HasteBoots.HayateReference

open InputIndexedOracle (World Input)
open NativeRootMessage (Digest)
open TranscriptFrame (lengthLimit)
open HayateCommands (Driver Mode verifier)
open HayateCommandSecurity (output)
open HayateCommandRun (setup begin)
open HayateByteDomain (D X)
open HayateXofReader (Verifier run)
open HayateArchive (State book capture boot)
open HayateClean (Work)
open HayateFull (Integrity)
open HayateInspection (histories report accept)
open HayatePublication (Policy)
open HayateLong (Circuit)
open HayateCircuit (Claim)
open HayateObserved (Packet)
open HayateNative (Batch Fused Prefixed Switching)
open HayateSchemas (fused prefixed switching single16 single17 singleKey)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500

variable {n g h l k : ℕ} {S B : Type}
    (driver : Driver S) (app : Input) (steps : ℕ)
    (init : Work (D n) (X n) B → Digest × S) (verify : S → Prop)
    (fit : app.length < lengthLimit) (isParent : app ≠ HayateChildren.app)

def finish (verify : S → Prop) : Option (Mode S) → Prop
  | some (.ready _ z) => verify z
  | _ => False

def machine := capture (verifier n driver)

def start := boot (n := n) (setup app init)

def claim {P P' : Type} {prof : Protocol16BlowupProfile} {r : ℕ} (fallback : Claim k)
    (out : Packet S P P' prof r k) (z : State n (Option (Mode S))) :=
  (output fallback out z.1).1

theorem asked (v : Verifier n S) (y : World) (z : S) (j : ℕ) :
    HayateCallList.asked (capture v) y (z,[]) j = HayateCallList.asked v y z j := by
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [HayateCallList.asked,HayateCallList.asked,ih,← HayateArchive.value v y z i]
    rfl

theorem reads :
    HayateFinitePath.Reads (verifier n driver) steps (setup app init) (finish verify) :=
  HayateReaderProgram.reads _ _ _ _ (fun h => h)

theorem recorded :
    HayateFinitePath.Reads (machine (n := n) driver) steps (start app init)
      (fun z => finish verify z.1) := by
  intro y z pass
  apply HayateArchive.finite
  apply reads driver app steps init verify
  rw [← HayateArchive.value]
  exact pass

include fit isParent in
theorem linked :
    histories (verifier n driver) steps (setup app init) (finish verify) := by
  intro y z pass db free
  cases e : run (verifier n driver) y (setup app init z) steps with
  | none => simp [e,finish] at pass
  | some u =>
    rw [e] at pass
    cases u with
    | pending => exact False.elim pass
    | ready c a =>
      have t := HayateCommandRun.valid n driver app fit isParent y (init z) steps e
      have walk : HayateFlow.Walk y
          (HayateCallList.asked (machine (n := n) driver) y (start app init z) steps) c := by
        rw [machine,start,boot,asked]
        exact t
      have h := (HayateLedger.chronological _ _ _ _ walk free).2
      unfold machine start boot at h
      rwa [HayateArchive.same] at h

end
end FormalProof4FHE.HasteBoots.HayateReference
