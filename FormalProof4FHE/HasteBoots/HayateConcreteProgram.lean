module
public import FormalProof4FHE.HasteBoots.HayateConcretePublicSecurity
public import FormalProof4FHE.HasteBoots.HayateWireEvents

@[expose] public section
/-!
# Concrete soundness of a fixed wired program

The error event includes every gate, all selected outputs and
canonical trace recovery. The verifier checks the selectors
against the fixed public circuit.
-/
namespace FormalProof4FHE.HasteBoots.HayateConcreteProgram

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
open HayateFull (probability)
open HayateSecurity (fails)
open HayateFullEvents (event Holds mono)
open HayateRemoveInspection (accepted gap)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22500

section

variable {m i k o r l : ℕ} {S P P' B : Type} {prof : Protocol16BlowupProfile}
    [Fintype B] [DecidableEq B]
    (prog : Program i k o) (key : Key) (load : S → Data P P' prof r k)
    (v : Verifier m (Option (Mode S))) (p : Circuit m l B) (steps q : ℕ)
    (init : Work (D m) (X m) B → Option (Mode S)) (verify : S → Prop)
    (test : State m (Option (Mode S)) → Prop) (bound : ℝ)

local notation "good" => finish (decision prog load verify)
local notation "error" => bad prog key load
local notation "risk" => event v steps p q init good error
local notation "missing" => gap v steps p q init good test
local notation "guarded" => accepted good test

local notation "measure" => event v steps p q init good


structure Bound : Prop where
  inspected : event (capture v) steps p q (boot init) guarded
    (fun z => error z.1) ≤ bound
  ordinary : risk ≤ missing + bound
  plaintext : ∀ plain : Option (Mode S) → (Fin o → C) → Prop,
    measure (failure prog key load plain) ≤ missing + bound + measure (honest prog key plain)

theorem transfer (fallback : Claim k) (read : Reads v steps init good)
    (h : probability (capture v) steps p q (boot init)
      guarded (claim fallback (packet prog key fallback load)) fails ≤ bound) :
    Bound prog key load v p steps q init verify test bound := by
  have obs : Reads (capture v) steps (boot init) guarded :=
    fun w z ok => HayateDriverHistory.recorded v steps init good read w z ok.1
  have sec : event (capture v) steps p q (boot init) guarded (fun z => error z.1) ≤ bound := by
    refine le_trans ?_ h
    rw [← HayateFullEvents.byClaim]
    apply mono _ _ _ _ _ _ obs
    exact fun _ _ ok err => breach prog key fallback load verify _ ok.1 err
  have all : risk ≤ missing + bound :=
    (HayateRemoveInspection.cost _ _ _ _ _ _ read test id error).trans (add_le_add le_rfl sec)
  refine ⟨sec,all,fun plain => ?_⟩
  exact (HayateFullEvents.split _ _ _ _ _ _ read error (honest prog key plain)
    (fun _ _ => contains prog key load verify plain _)).trans (add_le_add all le_rfl)

end

open HayateOnlineResult (check)
open HayatePublicStart (verifier start)
open HayatePreprocess (Setup cost)
open HayatePreprocessed (State)
open HayateLoggedReader (rotate switch)
open HayateStatementReader (rotation switching)
open HayateNative (Batch Fused Prefixed Switching)
open HayateCommands (Driver)
open HayateQueryEvents (Within)

variable {n g h l i o : ℕ} {S B : Type} [Fintype B] [DecidableEq B]
    (d : Setup → Driver S) (p : Circuit n l B) (steps q : ℕ)
    (init : Work (D n) (X n) B → S) (verify : State S → Prop)
    (limit : 1830 ≤ n) (hq : q ≤ 2^64)
    (prof : Protocol16BlowupProfile) (key : Key) (calls : ℕ) (hc : calls ≤ 2^40)

local notation "domain" => (Nat.le_trans (by decide : 34 ≤ 1830) limit)

include hq hc

theorem protocol16 (u : Batch)
    (prog : Program i u.gates o) (fallback : Claim u.gates)
    (load : State S → Data (Fused u g) (Switching u h) prof u.rows16 u.gates)
    (cap : Within (verifier n prof d) (cost prof + steps) calls
      (start prof key ∘ init) (finish (decision prog load verify))) :
    Bound prog key load (verifier n prof d) p (cost prof + steps) q (start prof key ∘ init) verify
      (check .fused u.limits.2.1 u.size
        (HayateClaimRoles.fused (g := g) prof u
          (rotate u.bits (rotation .fused u.gates u.size key)))
        (HayateClaimRoles.keys (g := h) prof u u.limits.2.1 false
          (switch .fused u.bits (switching .fused u.gates u.size key)))
        false domain key u.bits fallback (packet prog key fallback load)) (HayateConcrete.error q calls) := by
  exact transfer _ _ _ _ _ _ _ _ _ _ _ fallback
    (HayatePublicStart.reads n prof key d steps init (decision prog load verify))
    (HayateConcretePublicSecurity.protocol16 d p steps q init (decision prog load verify) limit hq
      prof key calls hc cap u fallback (packet prog key fallback load)).inspected

theorem protocol17 (u : Batch)
    (prog : Program i u.gates o) (fallback : Claim u.gates)
    (load : State S → Data (Prefixed u g) (Switching u h) prof u.rows17 u.gates)
    (cap : Within (verifier n prof d) (cost prof + steps) calls
      (start prof key ∘ init) (finish (decision prog load verify))) :
    Bound prog key load (verifier n prof d) p (cost prof + steps) q (start prof key ∘ init) verify
      (check .prefixed u.limits.2.2 u.size
        (HayateClaimRoles.prefixed (g := g) prof u
          (rotate u.bits (rotation .prefixed u.gates u.size key)))
        (HayateClaimRoles.keys (g := h) prof u u.limits.2.2 true
          (switch .prefixed u.bits (switching .prefixed u.gates u.size key)))
        true domain key u.bits fallback (packet prog key fallback load)) (HayateConcrete.error q calls) := by
  exact transfer _ _ _ _ _ _ _ _ _ _ _ fallback
    (HayatePublicStart.reads n prof key d steps init (decision prog load verify))
    (HayateConcretePublicSecurity.protocol17 d p steps q init (decision prog load verify) limit hq
      prof key calls hc cap u fallback (packet prog key fallback load)).inspected

theorem one16
    (prog : Program i 1 o) (fallback : Claim 1)
    (load : State S → Data (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1)
    (cap : Within (verifier n prof d) (cost prof + steps) calls
      (start prof key ∘ init) (finish (decision prog load verify))) :
    Bound prog key load (verifier n prof d) p (cost prof + steps) q (start prof key ∘ init) verify
      (check .fused (by decide) (by decide)
        (HayateClaimRoles.one16 (g := g) prof
          (rotate 0 (rotation .fused 1 (by decide) key)))
        (HayateClaimRoles.oneKey (g := h) prof (by decide : 162 ≤ 138*1024+192) false
          (switch .fused 0 (switching .fused 1 (by decide) key)))
        false domain key 0 fallback (packet prog key fallback load)) (HayateConcrete.error q calls) := by
  exact transfer _ _ _ _ _ _ _ _ _ _ _ fallback
    (HayatePublicStart.reads n prof key d steps init (decision prog load verify))
    (HayateConcretePublicSecurity.one16 d p steps q init (decision prog load verify) limit hq
      prof key calls hc cap fallback (packet prog key fallback load)).inspected

theorem one17
    (prog : Program i 1 o) (fallback : Claim 1)
    (load : State S → Data (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1)
    (cap : Within (verifier n prof d) (cost prof + steps) calls
      (start prof key ∘ init) (finish (decision prog load verify))) :
    Bound prog key load (verifier n prof d) p (cost prof + steps) q (start prof key ∘ init) verify
      (check .prefixed (by decide) (by decide)
        (HayateClaimRoles.one17 (g := g) prof
          (rotate 0 (rotation .prefixed 1 (by decide) key)))
        (HayateClaimRoles.oneKey (g := h) prof (by decide : 156 ≤ 138*1024+192) true
          (switch .prefixed 0 (switching .prefixed 1 (by decide) key)))
        true domain key 0 fallback (packet prog key fallback load)) (HayateConcrete.error q calls) := by
  exact transfer _ _ _ _ _ _ _ _ _ _ _ fallback
    (HayatePublicStart.reads n prof key d steps init (decision prog load verify))
    (HayateConcretePublicSecurity.one17 d p steps q init (decision prog load verify) limit hq
      prof key calls hc cap fallback (packet prog key fallback load)).inspected

end
end FormalProof4FHE.HasteBoots.HayateConcreteProgram
