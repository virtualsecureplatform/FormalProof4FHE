module
public import FormalProof4FHE.HasteBoots.HayateWirePlaintext
public import FormalProof4FHE.HasteBoots.HayateDriverHistory

@[expose] public section
/-!
# Joint risk for a wired program with arbitrary initialization

Only the finite-read property of the verifier is needed to pass
from the integrity of inspected executions to the joint event.
The plaintext guarantee charges one honest error for all outputs.
-/
namespace FormalProof4FHE.HasteBoots.HayateWireEvents

open HayateWireSelectors (Program)
open HayateStatementWords (Key C)
open HayateWirePlaintext (contains honest failure)
open HayateXofReader (Verifier)
open HayateArchive (capture boot)
open HayateFinitePath (Reads)
open HayateWirePacket (Data decision packet bad breach)
open HayateCircuit (Claim)
open HayateArchive (State)
open HayateClean (Work)
open HayateByteDomain (D X)
open HayateLong (Circuit)
open HayateReference (claim finish)
open HayateCommands (Mode)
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
    (v : Verifier m (Option (Mode S))) (p : Circuit m l B) (steps q : ℕ)
    (init : Work (D m) (X m) B → Option (Mode S)) (verify : S → Prop)
    (test : State m (Option (Mode S)) → Prop)

local notation "good" => finish (decision prog load verify)
local notation "error" => bad prog key load
local notation "risk" => event v steps p q init good error
local notation "missing" => gap v steps p q init good test
local notation "guarded" => accepted good test

local notation "measure" => event v steps p q init good

structure Bound : Prop where
  inspected : event (capture v) steps p q (boot init) guarded
    (fun z => error z.1) ≤ 1/2^131
  ordinary : Holds (capture v) steps (boot init) (fun z => good z.1) test →
    risk ≤ 1/2^131
  total : risk ≤ missing + 1/2^131
  pq128 : missing ≤ 7/2^131 → risk ≤ 1/2^128
  plaintext : ∀ plain : Option (Mode S) → (Fin o → C) → Prop,
    missing + measure (honest prog key plain) ≤ 7/2^131 →
    measure (failure prog key load plain) ≤ 1/2^128

theorem bound (fallback : Claim k) (read : Reads v steps init good)
    (h : Integrity (capture v) steps p q (boot init)
    guarded (claim fallback (packet prog key fallback load))) :
    Bound prog key load v p steps q init verify test := by
  have obs : HayateFinitePath.Reads (capture v) steps (boot init) guarded :=
    fun w z ok => HayateDriverHistory.recorded v steps init good read w z ok.1
  have sec : event (capture v) steps p q (boot init) guarded
      (fun z => error z.1) ≤ 1/2^131 := by
    refine le_trans ?_ h.1
    rw [← HayateFullEvents.byClaim]
    apply mono _ _ _ _ _ _ obs
    exact fun _ _ ok err => breach prog key fallback load verify _ ok.1 err
  have all : risk ≤ missing + 1/2^131 :=
    (HayateRemoveInspection.cost _ _ _ _ _ _ read test id error).trans (add_le_add le_rfl sec)
  refine ⟨sec,?_,all,fun extra => all.trans ((add_le_add extra le_rfl).trans (by norm_num)),?_⟩
  · intro covers
    exact (HayateRemoveInspection.covered _ _ _ _ _ _ read test covers id error).trans sec
  intro plain budget
  refine (HayateFullEvents.split _ _ _ _ _ _ read error (honest prog key plain)
    (fun _ _ => contains prog key load verify plain _)).trans ?_
  apply (add_le_add all le_rfl).trans
  rw [add_right_comm]
  exact (add_le_add budget le_rfl).trans (by norm_num)

end
end FormalProof4FHE.HasteBoots.HayateWireEvents
