module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndReceive

@[expose] public section
/-! Identify the batch visitor's packed shape, setup, table and extraction vector in the calling frame. -/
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
variable {expected equality factorRow : List Datum} {ans₂ : Reply}
    {m₉ m₁₀ m₁₁ m₁₂ m₁₃ m₁₄ m₁₅ m₁₆ : Heap}
variable {shape : ShapeBuilder} {sh : Datum}
open Loop.Wiring.Prelude (keyConfig)
variable {a₀ b₀ z₀ : Datum} {cfgRef shapePtr endPtr : Addr}
    {answers : List Datum} {qvs : List Datum}
open Parents (localPointer)
variable {checks : EndChecks} {sub₀ : Datum}
variable {cfg₀ ac₀ mask₀ proof₀ : Addr} {acc masks values terms : List Datum}
    {scalar nf : Nat}
open Parents (apart)
variable {pack₀ tablePtr tx₀ : Addr} {tmp tmpTy : Nat} {extra : Datum}
open HayateRustUllbcHeap (operand)
variable {g₀ : TerminalCell} {gates : Fin total → TerminalCell}
open HayateRustUllbcRelocate (map_eq)
def extractArgs (total : Nat) (proof : Addr) :=
  [Datum.bits total,localPointer 435,.pointer proof none,localPointer 443]

def extractPack (sh : Datum) (cfg : Addr) :=
  Datum.tuple [sh,.pointer cfg none,localPointer 76]

set_option maxHeartbeats 13500000 in
theorem extract_wire
    (tx : mem (.localSlot 1) = transcriptRef pin)
    (proof : mem (.localSlot 7) = .pointer (Parents.switching api n) none)
    (gates : mem (.localSlot 8) = .bits total)
    (cfg : mem (.localSlot 46) = .pointer cfg₀ none)
    (layout : mem (.localSlot 426) = factorShape num width nf terms)
    (many : false = singleGate api.kind) :
    Wired 20 302 mem (extractArgs total (batchVector api true n)) [76] ∧
    taken 20 302 mem (.localSlot 435) =
      extractPack (factorShape num width nf terms) cfg₀ := by
  rw [←overwrite tx,←overwrite proof,←overwrite gates,←overwrite cfg,←overwrite layout]
  cases api <;> first | contradiction | exact ⟨⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

def visitorPack := migrate push (factorRoot 435)
def visitorTable := migrate push (factorRoot 76)

theorem packed_layout
    (pack : mem (.localSlot 435) = extractPack (factorShape num width nf terms) cfg₀)
    (fixed : value push (factorShape num width nf terms) = factorShape num width nf terms) :
    BatchLayout visitorPack (migrate push cfg₀) visitorTable
      (factorShape num width nf terms) (enter 65 mem xs) := by
  have load : visitorPack.load (enter 65 mem xs) = some
      (.tuple [factorShape num width nf terms,.pointer (migrate push cfg₀) none,.pointer visitorTable none]) := by
    have copy := (mirror 65 mem xs).load (factorRoot 435)
    rw [factorRoot,Addr.load,pack] at copy
    change visitorPack.load (enter 65 mem xs) =
      some (.tuple [value push (factorShape num width nf terms),.pointer (migrate push cfg₀) none,
        .pointer visitorTable none]) at copy
    rw [fixed] at copy
    exact copy
  refine ⟨Parents.outer_push _,?_,?_,?_⟩
  all_goals rw [layoutField,Addr.load,load]; rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
