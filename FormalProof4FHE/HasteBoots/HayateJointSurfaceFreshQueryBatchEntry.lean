module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryBatchBorrow

@[expose] public section
/-! Recover the loop limit, closure state and both shared parameters of visit_gates from method 20. -/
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
open HayateRustUllbcEffects (base)
open HayateRustSource (sourceBody)
open HayateRustUllbcStore (away root_eq)
open Parents (Prepared)
variable {pin total : Nat} {table₀ : Addr} {fields₀ : HeaderData}
    {dims : Dimensions} {test₀ : DigitTest} {mid₀ : Heap}
theorem query_visitor_entry
    (ctx : CipherSource lib pick entry packet total fields₀)
    (methods : SwitchChecks lib dims test₀ radix other)
    (stamps : StampOrigin lib entry ids)
    (geom : ProfileWords entry.heap (.root (.allocation 0)) (keyWords num width))
    (fit : total < 2^64)
    (seen : Reach lib pick entry 20 x mem xs ans y a)
    (prior : Before lib 20 117 (enter 20 mem xs) p.mem)
    (valid : p.Valid (handler lib fuel depth) lib.cleanup 20)
    (loc : p.number = 117) (event : p.event = some ev)
    (size : ev.request.values.length = (sourceBody 64).arity) :
    let start := enter 64 ev.taken ev.request.values
    ∃ pin ptr, Visitor.known.Loaded total (Visitor.keyCell pin) [] start ∧
      VisitorInput pin start ptr num width := by
  have start := (ctx.init.frame (solo := false) seen (by intro h; contradiction)).1
  have params := stamps.switch_fields (solo := false) geom seen
  have live := ctx.init.storage.key_live (j := 117) start methods.std methods.read prior (by decide)
  obtain ⟨_,_,_,table⟩ := (ctx.columns (solo := false) seen).batch_retained start methods.std
    methods.read methods.batch ctx.init.storage prior (by decide)
  obtain ⟨_,sent⟩ := prepared_at valid loc event
  obtain ⟨pin,_,tx,ref,profile,base₀,rfl,secure⟩ := query_arguments (solo := false) ctx.init.storage
    start.transcript params prior sent size
  have data : Visitor.known.ParentData total pin p.mem := ⟨live.gates rfl,fun _ => tx⟩
  exact ⟨pin,_,Visitor.loaded (prepared_receipt valid loc event) data fit size,
    ref,visitor_table sent table size,profile,visitor_separate pin secure⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
