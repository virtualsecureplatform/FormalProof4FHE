module
public import FormalProof4FHE.HasteBoots.HayateProofRecord
public import FormalProof4FHE.HasteBoots.HayateWireEvents

@[expose] public section
/-!
# Wired gates with a proof-only log

The missing-inspection charge is measurable on the proof pass.
Plaintext correctness still requires the joint honest-output
error term for the selected wires.
-/
namespace FormalProof4FHE.HasteBoots.HayateProofWires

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
open HayateSuffixCapture (record trim)
open HayateProofRecord (missing)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22500

variable {m i k o r l : ℕ} {S P P' B : Type} {prof : Protocol16BlowupProfile}
    [Fintype B] [DecidableEq B]
    (prog : Program i k o) (key : Key) (load : S → Data P P' prof r k)
    (v : Verifier m (Option (Mode S))) (p : Circuit m l B) (cut steps q : ℕ)
    (init : Work (D m) (X m) B → Option (Mode S)) (verify : S → Prop)
    (test : State m (Option (Mode S)) → Prop)

local notation "budget" => (cut + steps)
local notation "keep" => record v cut
local notation "good" => finish (decision prog load verify)
local notation "error" => bad prog key load
local notation "risk" => event v budget p q init good error
local notation "outside" => missing v cut steps p q init good test
local notation "guarded" => accepted good test

local notation "measure" => event v budget p q init good

structure Bound : Prop where
  reads : Reads keep budget (boot init) (fun z => good z.1)
  inspected : event keep budget p q (boot init) guarded
    (fun z => error z.1) ≤ 1/2^131
  ordinary : Holds keep budget (boot init) (fun z => good z.1) test →
    risk ≤ 1/2^131
  total : risk ≤ outside + 1/2^131
  pq128 : outside ≤ 7/2^131 → risk ≤ 1/2^128
  plaintext : ∀ plain : Option (Mode S) → (Fin o → C) → Prop,
    outside + measure (honest prog key plain) ≤ 7/2^131 →
    measure (failure prog key load plain) ≤ 1/2^128

theorem stricter (h : Bound prog key load v p cut steps q init verify test)
    (check : State m (Option (Mode S)) → Prop) (sub : ∀ z, check z → test z) :
    event keep budget p q (boot init) (accepted good check) (fun z => error z.1) ≤ 1/2^131 := by
  have safe := h.inspected
  unfold accepted at safe ⊢
  rw [← HayateFullEvents.restrict keep budget p q (boot init) (fun z => good z.1)] at safe ⊢
  refine le_trans (HayateFullEvents.mono keep budget p q (boot init) (fun z => good z.1)
    h.reads ?_) safe
  exact fun _ _ _ yes => ⟨sub _ yes.1,yes.2⟩

theorem bound (fallback : Claim k) (read : Reads v budget init good)
    (count : ∀ world input, (HayateArchive.book v world (init input) cut).length = cut)
    (h : Integrity (capture v) budget p q (boot init)
      (accepted good (test ∘ trim cut)) (claim fallback (packet prog key fallback load))) :
    Bound prog key load v p cut steps q init verify test := by
  have secure := HayateWireEvents.bound prog key load v p budget q init verify
    (test ∘ trim cut) fallback read h
  have same := HayateProofRecord.measured v cut steps p q init good test count
  refine ⟨HayateSuffixEvents.reads v cut budget init good read,?_,?_,?_,?_,?_⟩
  · rw [HayateSuffixEvents.equal v cut steps p q init _ _ count]
    exact secure.inspected
  · intro ok
    exact secure.ordinary (HayateProofRecord.covered v cut steps init good test count ok)
  · rw [same]
    exact secure.total
  · rw [same]
    exact secure.pq128
  rw [same]
  exact secure.plaintext

theorem fromRecord (fallback : Claim k) (read : Reads v budget init good)
    (count : ∀ world input, (HayateArchive.book v world (init input) cut).length = cut)
    (safe : HayateProofRecord.Bound v cut steps p q init good test
      (fun z => (HayateCommandSecurity.output fallback (packet prog key fallback load) z).1)) :
    Bound prog key load v p cut steps q init verify test := by
  apply bound prog key load v p cut steps q init verify test fallback read count
  have h := safe.inspected
  unfold Integrity at h
  rw [HayateSuffixCapture.mass _ _ _ _ _ _ _ _ _ count,
    HayateSuffixCapture.mass _ _ _ _ _ _ _ _ _ count] at h
  exact h

end
end FormalProof4FHE.HasteBoots.HayateProofWires
