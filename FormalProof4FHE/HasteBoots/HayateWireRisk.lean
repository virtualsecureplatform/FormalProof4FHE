module
public import FormalProof4FHE.HasteBoots.HayateWirePacket

@[expose] public section
/-!
# One integrity bound for the whole public program

The event includes every gate wire, the requested outputs and
failure to recover any of the gate traces. Changing the acceptance
predicate to omit the inspection incurs one joint coverage cost.
-/
namespace FormalProof4FHE.HasteBoots.HayateWireRisk

open NativeRootMessage (Digest)
open HayateWireSelectors (Program)
open HayateStatementWords (Key)
open HayateWirePacket (Data decision packet bad breach)
open HayateCircuit (Claim)
open HayateArchive (State)
open HayateClean (Work)
open HayateByteDomain (D X)
open HayateLong (Circuit)
open HayateReference (machine start claim finish)
open HayateCommands (Driver Mode verifier)
open HayateCommandRun (setup)
open HayateProfileBytes (app)
open HayateFull (Integrity)
open HayateFullEvents (event Holds mono)
open HayateRemoveInspection (accepted gap)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22500

variable {m i k o r l : ℕ} {S P P' B : Type} {prof : Protocol16BlowupProfile}
    [Fintype B] [DecidableEq B]
    (prog : Program i k o) (key : Key) (load : S → Data P P' prof r k)
    (driver : Driver S) (p : Circuit m l B) (steps q : ℕ)
    (init : Work (D m) (X m) B → Digest × S) (verify : S → Prop)
    (test : State m (Option (Mode S)) → Prop)

local notation "run" => verifier m driver
local notation "good" => finish (decision prog load verify)
local notation "error" => bad prog key load
local notation "risk" => event run steps p q (setup app init) good error
local notation "missing" => gap run steps p q (setup app init) good test
local notation "guarded" => accepted good test

structure Bound : Prop where
  inspected : event (machine driver) steps p q (start app init) guarded
    (fun z => error z.1) ≤ 1/2^131
  ordinary : Holds (machine driver) steps (start app init) (fun z => good z.1) test →
    risk ≤ 1/2^131
  total : risk ≤ missing + 1/2^131
  pq128 : missing ≤ 7/2^131 → risk ≤ 1/2^128

theorem bound (fallback : Claim k) (h : Integrity (machine driver) steps p q (start app init)
    guarded (claim fallback (packet prog key fallback load))) :
    Bound prog key load driver p steps q init verify test := by
  have read := HayateReference.reads driver app steps init (decision prog load verify)
  have obs : HayateFinitePath.Reads (machine driver) steps (start app init) guarded :=
    fun w z ok => HayateReference.recorded driver app steps init (decision prog load verify)
      w z ok.1
  have sec : event (machine driver) steps p q (start app init) guarded
      (fun z => error z.1) ≤ 1/2^131 := by
    refine le_trans ?_ h.1
    rw [← HayateFullEvents.byClaim]
    apply mono _ _ _ _ _ _ obs
    exact fun _ _ ok err => breach prog key fallback load verify _ ok.1 err
  have all : risk ≤ missing + 1/2^131 :=
    (HayateRemoveInspection.cost _ _ _ _ _ _ read test id error).trans (add_le_add le_rfl sec)
  refine ⟨sec,?_,all,fun extra => all.trans ((add_le_add extra le_rfl).trans (by norm_num))⟩
  intro covers
  exact (HayateRemoveInspection.covered _ _ _ _ _ _ read test covers id error).trans sec

end
end FormalProof4FHE.HasteBoots.HayateWireRisk
