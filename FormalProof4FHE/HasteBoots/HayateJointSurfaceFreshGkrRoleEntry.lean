module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRoleBorrow

@[expose] public section
/-! Identify wrapper parameters in the submitted inventory and separate the transcript borrow. -/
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

open NativeRootMessage (Digest)
open HayateRustVerifiers (role)
variable {ids : Fin 4 → Digest} {words : List ProfileWord} {cell : Nat}

structure WrapperParam (b : Bool) (ver : Entry) (m : Heap) : Prop where
  shared : ∃ tx root ptr, m (.localSlot 1) = txCell tx ∧ tx ≠ root ∧
    HelperAt .direct16 (helperSlot ver) (baseDepth b ver) root ptr m

theorem RoleProfile.wrapper
    (params : RoleProfile b ver mem ptr root) (safe : Storage lib)
    (path : Before lib (role b ver) (lookupBlock b ver) origin mem)
    (sent : Sends (role b ver) (lookupBlock b ver) (lookupWrapper b ver) mem after)
    (separate : tx ≠ 2*root+1)
    (loan : ∀ m, Locals (role b ver) (lookupBlock b ver) mem m →
      value push (m (.localSlot (roleTransmit b ver))) = txCell tx) :
    WrapperParam b ver after := by
  obtain ⟨_,_,_,ops,save,rfl,args⟩ :=
    sent.unpack (keep := []) (by cases b <;> cases ver <;> rfl)
  refine ⟨tx,_,_,(args 0 (roleTransmit b ver) (by cases b <;> cases ver <;> rfl)).trans
    (loan _ ops),separate,params.sent save ?_⟩
  have ref := (args (helperSlot ver-1) (lookupParam b ver) (by cases b <;> cases ver <;> rfl)).trans
    (congrArg (value push) (params.borrow safe path ops))
  rw [show helperSlot ver - 1 + 1 = helperSlot ver by cases ver <;> rfl] at ref
  exact ref

theorem StampOrigin.lookup_rotation (stamps : StampOrigin lib entry ids)
    (geom : ProfileWords entry.heap (.root (.allocation 0)) (lookupWords true ver))
    (seen : Reach lib pick entry (role true ver) x mem xs ans y a)
    (call : Nested lib (role true ver) (lookupBlock true ver) (lookupWrapper true ver)
      (enter (role true ver) mem xs) after) :
    WrapperParam true ver after := by
  obtain ⟨m,prior,sent⟩ := call
  have context := stamps.rotation_fields geom seen
  have keep := rotation_saved stamps.storage stamps.host prior (by cases ver <;> decide +kernel)
  obtain ⟨arg,ptr,params⟩ := context.existing keep
  obtain ⟨root,loc⟩ := params.location
  have profile := RoleProfile.of_parameters (b := true) (ver := ver) arg params loc
  refine profile.wrapper stamps.storage prior sent (tx := 2*rotationTranscript ver) (by omega) ?_
  intro m ops
  rw [row_rotation_loan stamps.storage prior ops]
  rfl

theorem StampOrigin.lookup_switch (stamps : StampOrigin lib entry ids)
    (init : KeyOrigin lib entry packet k) (std : PreludeMethods lib radix other)
    (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (one : entry.api.kind = .direct16 → k = 1)
    (geom : ProfileWords entry.heap (.root (.allocation 0)) (lookupWords false entry.api.kind))
    (seen : Reach lib pick entry (role false entry.api.kind) x mem xs ans y a)
    (call : Nested lib (role false entry.api.kind) (lookupBlock false entry.api.kind)
      (lookupWrapper false entry.api.kind) (enter (role false entry.api.kind) mem xs) after) :
    WrapperParam false entry.api.kind after := by
  obtain ⟨m,prior,sent⟩ := call
  let solo := singleGate entry.api.kind
  have same : role false entry.api.kind = (keySite solo).path.method := by
    unfold solo; cases entry.api <;> rfl
  have use := prior
  rw [same] at seen use
  have start := (init.frame seen (fun h =>
    one (by unfold solo at h; cases e : entry.api <;> rw [e] at h <;> first | rfl | contradiction))).1
  have live := init.storage.key_live start std read use (by unfold solo; cases entry.api <;> rfl)
  obtain ⟨id,transcript⟩ := live.transcript start
  have params₀ := stamps.switch_fields (solo := solo) geom seen
  have early : Before lib (endpointMethod solo) (lookupBlock false entry.api.kind)
      (enter (keySite solo).path.method mem xs) m := by
    rw [show endpointMethod solo = (keySite solo).path.method by cases solo <;> rfl]
    exact use
  obtain ⟨ref,ptr,sec,data⟩ := init.storage.extraction_words start.transcript params₀ early
    (by unfold solo; cases entry.api <;> decide +kernel)
  obtain ⟨root,loc⟩ := data.location
  have profile := RoleProfile.of_parameters (b := false) (ver := entry.api.kind) ref data loc
  have apart₀ : 2*(2*id)+1 ≠ root := by
    intro eq
    have good := sec _ loc
    rw [←eq,transcript_cell] at good
    contradiction
  refine profile.wrapper init.storage prior sent (tx := 2*(2*(2*id)+1)+1) (by omega) ?_
  intro m ops
  rw [row_key_loan init.storage prior ops transcript]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
