module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshExtractPath

@[expose] public section
/-! Decode the zero reader result through the two map_err and branch sequences used by Rust. -/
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
def endMethod (solo : Bool) := if solo then 19 else 79
def endResult (solo : Bool) := if solo then 242 else 12
def endMapped (solo : Bool) := if solo then 241 else 11
def endFlow (solo : Bool) := if solo then 240 else 10
def endSlot (solo : Bool) := if solo then 239 else 9

def subclaimCell (query expected equality : List Datum) :=
  Datum.data 333 none [.vector query,.vector expected,.vector equality]

def unwrapEnd (solo : Bool) : List Nat :=
  if solo then [195,198,199,200] else [4,6,7,8]

theorem read_subclaim (steps : Walk lib (endMethod solo) (unwrapEnd solo) mem after)
    (ret : mem (.localSlot (endResult solo)) = okValue 336 (subclaimCell rows expected equality)) :
    after (.localSlot (endSlot solo)) = subclaimCell rows expected equality := by
  have eq : unwrapEnd solo = [if solo then 195 else 4, if solo then 198 else 6,
      if solo then 199 else 7, if solo then 200 else 8] := by cases solo <;> rfl
  rw [eq] at steps
  obtain ⟨m,convert,steps⟩ := steps.uncons
  obtain ⟨m',branch,steps⟩ := steps.uncons
  obtain ⟨m'',tag,last⟩ := steps.uncons
  have mapped : m (.localSlot (endMapped solo)) = okValue 605 (subclaimCell rows expected equality) := by
    apply convert.observed
    intro _ _ _
    rw [←overwrite ret]
    cases solo <;> rfl
  have flow : m' (.localSlot (endFlow solo)) = okValue 604 (subclaimCell rows expected equality) := by
    apply branch.observed
    intro _ _ _
    rw [←overwrite mapped]
    cases solo <;> rfl
  have cell : m'' (.localSlot (endFlow solo)) = okValue 604 (subclaimCell rows expected equality) := by
    apply tag.observed
    intro _ _ _
    rw [←overwrite flow]
    cases solo <;> rfl
  apply last.single.observed
  intro _ _ _
  rw [←overwrite cell]
  cases solo <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
