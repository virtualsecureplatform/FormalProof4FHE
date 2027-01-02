module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBuildCarry

@[expose] public section
/-! Locate the complete sequence of switch assembly calls between the sampled input and schedule check. -/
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
def buildRoute (solo : Bool) : List Nat :=
  if solo then [247,249,252,255,259] else [318,322,326,331,335,339,343,347,350,352,353]

def buildPrior (solo : Bool) : Incoming :=
  if solo then fun
    | 249 => some 247
    | 252 => some 249
    | 255 => some 252
    | 259 => some 255
    | 262 => some 259
    | _ => none
  else fun
    | 322 => some 318
    | 326 => some 322
    | 331 => some 326
    | 335 => some 331
    | 339 => some 335
    | 343 => some 339
    | 347 => some 343
    | 350 => some 347
    | 352 => some 350
    | 353 => some 352
    | 354 => some 353
    | _ => none

set_option maxRecDepth 120000 in
set_option maxHeartbeats 60000000 in
theorem build_incoming (solo : Bool) :
    uniqueFrom (endpointMethod solo) (buildPrior solo) = true := by
  cases solo <;> decide +kernel

theorem ExecutedQuery.unique (init : KeyOrigin machine input₀ packet total)
    (one : ExecutedQuery machine point input₀ solo arg₁)
    (two : ExecutedQuery machine point input₀ solo arg₂) : arg₁ = arg₂ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,a,seen,left⟩ := one
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,b,hit,right⟩ := two
  cases role_path_unique init a b (by cases solo <;> decide)
  cases unique_occurrence (unique_check solo) a.2.1.top a.2.2.2 seen hit
  exact left.symm.trans right

theorem builder_path (init : KeyOrigin lib entry packet k) (one : solo = true → k = 1)
    (methods : SwitchChecks lib dims test₀ radix other)
    (visit : VisitedFrame lib pick entry fuel depth (endpointMethod solo) x mem xs post ans y a ps)
    (read : Occurs ps (prepareDigitPC solo) p) (sample : p.mem (.localSlot (queryLocal solo)) = pts)
    (seen : Occurs ps (stageCheck solo) r)
    (slot₀ : r.mem (.localSlot (stageLocal solo)) = .vector reg) :
    ∃ first m', Occurs ps (buildStart solo) first ∧ BuildAt solo entry.api packet pts first.mem ∧
      Walk lib (endpointMethod solo) (buildRoute solo ++ [buildEnd solo]) first.mem m' ∧
      m' (.localSlot (stageLocal solo)) = .vector reg := by
  have same : endpointMethod solo = (keySite solo).path.method := by cases solo <;> rfl
  have run := visit.2.2.2
  have frame := visit.1
  rw [same] at frame
  obtain ⟨start,proofData⟩ := init.frame frame one
  have prior := read.prefix_run run
  rw [same] at prior
  have ready := init.storage.key_live start methods.std methods.read prior (by cases solo <;> rfl)
  have begin₀ : BuildAt solo entry.api packet pts p.mem :=
    ⟨ready.transcript start,proofData.saved ready.inputs,sample⟩
  obtain ⟨end₀,hit,held⟩ := staged init.storage run seen slot₀
  obtain ⟨r,first,steps⟩ := hit.segment (pcs := buildRoute solo) (src := buildStart solo)
    run (build_incoming solo) visit.2.1.top (by cases solo <;> rfl)
  exact ⟨_,_,first,begin₀.from_check init.storage run read first,
    steps.append (.cons (hit.move run) (.nil _)),held⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
