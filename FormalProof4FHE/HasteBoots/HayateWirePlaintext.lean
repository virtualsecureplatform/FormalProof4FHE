module
public import FormalProof4FHE.HasteBoots.HayateWireRisk

@[expose] public section
/-!
# Application error for a fixed wired program

The honest plaintext error refers to canonical evaluation of all
selected outputs together. No independence across gates or outputs
is required. There is no assertion about the size of this error.
-/
namespace FormalProof4FHE.HasteBoots.HayateWirePlaintext

open HayateWireRisk (Bound)
open HayateStatementWords (C value)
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
local notation "measure" => event run steps p q (setup app init) good

variable (plain : Option (Mode S) → (Fin o → C) → Prop)

def honest (z : Option (Mode S)) :=
  ∀ h : prog.Valid, ¬ plain z ((prog.dag h key).evalOutputs (value ∘ prog.inputs))

def failure (z : Option (Mode S)) := error z ∨ ¬ plain z (value ∘ prog.outputs)

theorem contains (z : Option (Mode S)) (ok : good z)
    (wrong : failure prog key load plain z) : error z ∨ honest prog key plain z := by
  by_cases bad : error z
  · exact .inl bad
  right
  intro h correct
  rcases z with _|(_|_) <;> try exact False.elim ok
  rename_i s
  have safe : ¬ (prog.submit h key (load s).wires (load s).handoff).wrong :=
    fun breach => bad (fun _ => .inl breach)
  have eq : value ∘ prog.outputs = (prog.dag h key).evalOutputs (value ∘ prog.inputs) :=
    by_contra (fun ne => safe (.inr ne))
  exact (wrong.resolve_left bad) (eq.symm ▸ correct)

variable (h : Bound prog key load driver p steps q init verify test)
include h

theorem total :
    measure (failure prog key load plain) ≤ missing + measure (honest prog key plain) + 1/2^131 := by
  have read := HayateReference.reads driver app steps init (decision prog load verify)
  refine (HayateFullEvents.split _ _ _ _ _ _ read error (honest prog key plain)
    (fun _ _ => contains prog key load verify plain _)).trans ?_
  rw [add_right_comm]
  exact add_le_add h.total le_rfl

theorem pq128 (budget : missing + measure (honest prog key plain) ≤ 7/2^131) :
    measure (failure prog key load plain) ≤ 1/2^128 :=
  (total _ _ _ _ _ _ _ _ _ _ _ h).trans ((add_le_add budget le_rfl).trans (by norm_num))

end
end FormalProof4FHE.HasteBoots.HayateWirePlaintext
