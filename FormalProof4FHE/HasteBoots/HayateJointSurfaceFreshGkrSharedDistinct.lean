module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSharedTransmit

@[expose] public section
/-! Prove fresh form storage cannot alias the transcript in either algebra frame. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustAccepted (Surface)
open HayateRustRoles (singleGate)
open HayateRustCalls (Call)
open HayateRustSource (count)
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 135000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer signal unequal same_value)
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterRef
open Loop.Wiring (Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open Erasure (State written)
open HayateRustUllbcStore (replace)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcHashState (encode)
open HayateRustTokens (Token)
open Wire (Bytes)
open Loop.Wiring.Prelude (okValue)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {test : Heap → Prop} {compute : PairMethod} {label : Bytes}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
open Loop.Wiring.Prelude (ReadOnly)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
variable {pp : Addr} {q : Datum}
open Loop (Incoming uniqueFrom)
variable {ps : List (Passage S)} {p p' e : Passage S} {back : Incoming} {ev : Receipt}
    {a : Call α} {id tag : Nat}
open HayateRustUllbcEval (tagOrBits)
open HayateRustEntry (Entry)
open Parents (Nested Sends carries apart reborrow keeps)
open HayateRustUllbcEffects (base destination)
open HayateRustUllbcStore (away root_eq)
variable {ver : Entry} {b : Bool}
    {more dead cleanup marks₀ : List Nat} {inner m : Heap} {tx ℓ : Nat}

open Loop (Word)
variable {w h n₀ : Nat} {op : Nat → Datum} {r : Root}

variable {calls : BindGeometry lib ver}

open Parents (Locals readPart)
open Loop.Wiring (front)
open Loop.Wiring.Scratch (splitSteps)
variable {job : IssueArgs}

variable {g : AlgebraArgs} {root : Nat}

variable {make : JobBuilder} {js : JobSite} {middle : Heap}

theorem tx_unique (same : txCell tx = txCell n) : tx = n := by
  simpa only [txCell,Datum.pointer.injEq,Addr.root.injEq,Root.allocation.injEq,and_true]
    using same

theorem first_form_root (methods : JobMethods lib make (jobSite b ver))
    (stable : StableJobs make)
    (first : Nested lib (lookupWrapper b ver) (rowEnd (lookupWrapper b ver))
      (innerVerifier ver) origin middle) :
    FormPointer ((jobSite b ver).rowSlot+1) (2*(jobSite b ver).linear) middle := by
  cases ver <;> cases b <;> exact (methods.delivered_at stable first).2

theorem form_sent (first : FormPointer ((jobSite b ver).rowSlot+1) root middle)
    (even₀ : ∃ r, root = 2*r) (odd₀ : ∃ t, tx = 2*t+1)
    (live : RowLive (innerVerifier ver) ℓ tx middle)
    (second : Nested lib (innerVerifier ver) (rowEnd (innerVerifier ver))
      (algebraFor ver) middle after)
    (safe : RowStorage lib) (storage : JobStorage lib) :
    after (.localSlot 1) = txCell (2*tx+1) ∧
      (2*tx+1) ≠ 2*root+1 ∧ atRow 5 (2*root+1) after := by
  obtain ⟨r,hr⟩ := even₀
  obtain ⟨t,ht⟩ := odd₀
  have free : 2*tx+1 ≠ 2*root+1 := by omega
  cases ver with
  | direct16 =>
    have view : FormPointer 5 root middle := by cases b <;> exact first
    have sent := view.direct live.transcript second
    exact ⟨sent.1,free,sent.2⟩
  | _ =>
    have view : FormPointer 6 root middle := by cases b <;> exact first
    exact ⟨live.sent safe (by decide) second rfl rfl,free,view.stack storage second⟩

theorem transmitted_forms
    (methods : JobMethods lib make (jobSite b api.kind)) (stable : StableJobs make)
    (safe : RowStorage lib) (storage : JobStorage lib)
    (fixed : value push packet = packet)
    (start : RowArgument (lookupWrapper b api.kind) packet (decompositionAddr api b) origin)
    (first : Nested lib (lookupWrapper b api.kind) (rowEnd (lookupWrapper b api.kind))
      (innerVerifier api.kind) origin middle)
    (second : Nested lib (innerVerifier api.kind) (rowEnd (innerVerifier api.kind))
      (algebraFor api.kind) middle after) (end₀ : after (.localSlot 1) = txCell tx)
    (forms : FullRequests 5 rows after) : SharedForms tx rows after := by
  obtain ⟨_,u,live,_,_⟩ := start.comparisons safe fixed first
  obtain ⟨_,v,base₀,_,_⟩ := start
  have arg := base₀.sent safe (by cases b <;> cases api <;> decide) first
    (by cases b <;> cases api <;> rfl) (by cases b <;> cases api <;> rfl)
  have rel := tx_unique (live.transcript.symm.trans arg)
  obtain ⟨ref,free,at₀⟩ := form_sent (first_form_root methods stable first) ⟨_,rfl⟩
    ⟨_,rel⟩ live second safe storage
  exact ⟨forms,_,(tx_unique (end₀.symm.trans ref)).symm ▸ free,at₀⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
