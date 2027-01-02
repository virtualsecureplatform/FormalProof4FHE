module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshShapeColumns

@[expose] public section
/-! Recover the extraction inputs from one successful Rust frame and the checked public setup. -/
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

structure ExtractInputs (solo : Bool) (api : Surface) (packet : Datum) (k : Nat)
    (g : HeaderData) (sh : Datum) (mem : Heap) : Prop where
  transcript : HasTranscript mem
  data : KeyPacket api packet mem
  setup : ∃ ptr, mem (.localSlot (keyPointer solo)) = .pointer ptr none ∧
    SecureRef true ptr ∧ ptr.load mem = some keyConfig
  columns : EndColumns solo g mem
  gates : solo = false → mem (.localSlot 8) = .bits k
  shape : mem (.localSlot (shapeLocal solo)) = sh

theorem CipherSource.extract_inputs (ctx : CipherSource lib pick entry packet k fields₀)
    (stamps : StampOrigin lib entry ids)
    (geom : ProfileWords entry.heap (.root (.allocation 0)) (keyWords num width))
    (methods : ShapeMethods lib shape other) (checks : SwitchChecks lib dims test₀ radix other)
    (one : solo = true → k = 1)
    (reach : Reach lib pick entry (endpointMethod solo) x mem xs ans y a)
    (prior : Before lib (endpointMethod solo) (extractBlock solo) (enter (endpointMethod solo) mem xs) after) :
    ∃ sh, shape num width = some sh ∧ ExtractInputs solo entry.api packet k fields₀ sh after := by
  have name : endpointMethod solo = (keySite solo).path.method := by cases solo <;> rfl
  rw [name] at reach
  obtain ⟨start,data⟩ := ctx.init.frame reach one
  have params := stamps.switch_fields (solo := solo) geom reach
  have cols := ctx.columns (solo := solo) reach
  rw [←name] at start data params cols
  have result := end_shape ctx.init.storage start params methods checks prior
  have cells := cols.terminal ctx.init.storage start checks prior
  rw [name] at start prior
  have live := ctx.init.storage.key_live start checks.std checks.read prior (by cases solo <;> decide)
  rw [name] at data
  exact ⟨_,result,live.transcript start,data.saved live.inputs,live.setup,cells,live.gates,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
