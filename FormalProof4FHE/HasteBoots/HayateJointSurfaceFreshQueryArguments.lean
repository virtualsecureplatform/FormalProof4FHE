module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryGeometry

@[expose] public section
/-! Transport the public matrix parameters into the direct query and the batched visitor from the actual prepared receipt. -/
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
set_option maxRecDepth 62000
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
open NativeRootMessage (Digest)
open Parents (Locals readPart ambient)
open Loop.Wiring.Scratch (splitSteps locals_kept)
variable {ids : Fin 4 → Digest} {lo len cell : Nat} {m : Heap} {arg body : Datum}
open HayateRustSource (sourceBody)

def queryChild (solo : Bool) := if solo then 59 else 64

theorem query_arguments
    (safe : Storage lib) (start : HasTranscript origin)
    (params : SwitchParameters origin ids (keyWords num width))
    (prior : Before lib (endpointMethod solo) (queryBlock solo) origin mem)
    (sent : PreparedAt (endpointMethod solo) (queryBlock solo) mem m ev)
    (size : ev.request.values.length = (sourceBody (queryChild solo)).arity) :
    let child := MachineCode.enter (queryChild solo) ev.taken ev.request.values
    ∃ id ptr, mem (.localSlot 1) = transcriptRef id ∧
      child (.localSlot 2) = .pointer ptr none ∧ QueryProfile child ptr num width ∧
      ∃ base, ptr = migrate push base ∧ SecureRef true base := by
  have held := safe.query_parameters start prior
  obtain ⟨src₀,ptr,secure,data⟩ := params
  have now := data.stage_kept secure held
  have arg := query_profile sent.ops ((held.slot (by decide)).trans src₀) now.cell
  have profile : QueryProfile mem (profileRole ptr 2) num width :=
    ⟨now.roles.1,now.geometry ⟨2,0,num⟩ (by simp [keyWords]),
      now.geometry ⟨2,1,width⟩ (by simp [keyWords])⟩
  have ref := sent.argument (n := 1) (d := profileSlot solo) size (by cases solo <;> rfl)
  have saved := sent.saved [] (by cases solo <;> decide +kernel)
  obtain ⟨id,tx⟩ := start
  exact ⟨id,_,(held.slot List.mem_cons_self).trans tx,ref.trans (congrArg (value push) arg),
    profile.enter ⟨_,_,saved,rfl⟩,profileRole ptr 2,rfl,secure⟩

theorem direct_query_args (safe : Storage lib) (start : HasTranscript origin)
    (params : SwitchParameters origin ids (keyWords num width))
    (prior : Before lib 19 92 origin mem)
    (sent : PreparedAt 19 92 mem m ev)
    (size : ev.request.values.length = (sourceBody 59).arity) :
    ∃ tr pp, KnownArgs (MachineCode.enter 59 ev.taken ev.request.values) tr pp num width := by
  obtain ⟨id,ptr,tx,profile,⟨out,n,w⟩,_⟩ := query_arguments (solo := true) safe start params prior sent size
  have ref := sent.argument (k := 59) (n := 0) (d := 121) size rfl
  have take := sent.ops.extract (lo := 5) (len := 1) (dst := 121) tx
    (by decide +kernel) (val := transcriptRef id) (by
      intro _ live
      rw [←overwrite live]
      rfl)
  exact ⟨_,ptr,ref.trans (congrArg (value push) take),profile,out,n,w⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
