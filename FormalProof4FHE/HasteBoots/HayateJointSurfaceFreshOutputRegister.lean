module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshOutputBatch

@[expose] public section
/-! Match both groups to one stage read and retain the executed output query source. -/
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
open HayateRustMir (Tick SiteRef)
open HayateRustVerifiers (role)
variable {ref : SiteRef} {x₁ y₁ : S} {qs : List (Passage S)} {ys : List Datum}
    {ans₁ : Reply} {a₁ : Call α} {fuel₁ depth₁ : Nat} {post₁ : Heap} {bb : Bool}
variable {pts input head₀ tail₀ : Datum} {reg : List Datum} {out : Option (List Datum)}
variable {build : SwitchBuilders} {P : Heap → Prop}
variable {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {arg₁ arg₂ : Datum} {r : Passage S} {m₄ m₅ m₆ m₇ m₈ : Heap}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
variable {cells₀ endRows : List Datum} {ty off : Nat} {place : Place}
variable {q₀ : Passage (State α T)} {ps₁ : List (Passage (State α T))}
def ExecutedOutput (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (solo : Bool) (endPoint : Datum) :=
  ∃ fuel depth start mem xs post ans stop a path p,
    VisitedFrame machine point input fuel depth (endpointMethod solo) start mem xs post ans stop a path ∧
    Occurs path (buildStart solo) p ∧ TerminalRead solo p.mem endPoint

def RegisteredEnds (build : SwitchBuilders) (solo : Bool) (pts : Datum) (digits : List Datum)
    (endPoint : Datum) (endRows reg : List Datum) :=
  ∃ rows, pts = .vector rows ∧
    if solo then DirectEnds build rows digits endPoint endRows reg
    else BatchEnds build rows digits endPoint endRows reg

theorem ExecutedQuery.both (init : KeyOrigin machine input₀ packet k)
    (one : solo = true → k = 1) (shape : solo = singleGate input₀.api.kind)
    (data : InHeaderPacket packet (digitAddr input₀.api) (.vector digits))
    (end₀ : extractionData input₀.api solo packet endRows)
    (methods : SwitchChecks machine dims test₀ radix other)
    (builders : BuildMethods machine build)
    (sample : ExecutedQuery machine point input₀ solo pts)
    (live : pts = .vector rows)
    (visit : VisitedFrame machine point input₀ fuel depth (endpointMethod solo)
      start mem xs post ans stop a ps₁)
    (seen : Occurs ps₁ (stageCheck solo) q₀)
    (slot₀ : q₀.mem (.localSlot (stageLocal solo)) = .vector reg) :
    ∃ endPoint, ExecutedOutput machine point input₀ solo endPoint ∧
      RegisteredEnds build solo pts digits endPoint endRows reg := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,early,frame,read,arg⟩ := sample
  cases role_path_unique init visit frame (by cases solo <;> decide)
  obtain ⟨first,_,hit,ready,path,stages⟩ := builder_path init one methods visit read (arg.trans live)
    seen slot₀
  have source : ∀ q, TerminalRead solo first.mem q → ExecutedOutput machine point input₀ solo q :=
    fun _ h => ⟨_,_,_,_,_,_,_,_,_,_,_,visit,hit,h⟩
  cases solo
  · obtain ⟨q,ref,both⟩ := batch_ends ready shape data end₀ builders path stages
    exact ⟨q,source _ ref,rows,live,both⟩
  obtain ⟨q,ref,both⟩ := direct_ends ready shape data end₀ builders path stages
  exact ⟨q,source _ ref,rows,live,both⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
