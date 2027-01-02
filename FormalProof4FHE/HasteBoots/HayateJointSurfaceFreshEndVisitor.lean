module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndArguments

@[expose] public section
/-! Retain the batch columns and the actual proof table throughout the visit and select the current row. -/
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
theorem extractionInvariant (pin : Nat) (cfg proof : Addr) (sh : Datum) (gates : Fin total → TerminalCell) :
    VisitorInvariant .extract pin (ExtractionArgs pin cfg proof sh gates) :=
  ⟨by intro h; contradiction,fun h live => h.saved live,fun h r => h.write r⟩

def extractTuple (n : Nat) (proof : Addr) : Datum :=
  .tuple [.bits n,.pointer visitorPack none,.pointer proof none]

theorem extract_tuple (ops : FixedArgs 65 4 mem m xs)
    (args : ExtractionArgs pin cfg₀ proof₀ sh gates mem)
    (ready : Visitor.extract.Loaded total (Visitor.keyCell pin) [] mem)
    (idx : Loop.Word mem 7 n) :
    xs[1]? = some (extractTuple n proof₀) := by
  rw [ops.moved 1 17 rfl]
  obtain ⟨b,h,done⟩ := ops.ops
  have result : ((source 65 4).bind (fun b => localSteps b.body mem)).map
      (fun r => r (.localSlot 17)) = some (m (.localSlot 17)) := by
    rw [h,Option.bind_some,done]
    rfl
  rw [←overwrite args.args,←overwrite args.records,←overwrite ready.ref,←overwrite idx.1] at result
  exact result.symm

def batchPack := migrate push visitorPack
def batchTable := migrate push visitorTable

structure ExtractCallback (pin : Nat) (cfg proof : Addr) (sh : Datum)
    (n : Nat) (g : TerminalCell) (mem : Heap) : Prop where
  recv : mem (.localSlot 1) = allocated (workerCell 79)
  cap : mem (.allocation (workerCell 79)) = captured 650 (callbackTx pin) []
  args : mem (.localSlot 2) = value push (extractTuple n proof)
  layout : BatchLayout batchPack (migrate push cfg) batchTable sh mem
  apart : BatchSeparate batchPack (migrate push cfg) batchTable (migrate push proof) (callbackTx pin)
  cells : g.Loaded (migrate push cfg) batchTable (migrate push proof) n mem

theorem ExtractionArgs.callback (gate : Fin total)
    (ops : FixedArgs 65 4 mem m xs)
    (args : ExtractionArgs pin cfg₀ proof₀ sh gates mem)
    (ready : Visitor.extract.Loaded total (Visitor.keyCell pin) [] mem)
    (idx : Loop.Word mem 7 gate.val) (held : SavedSlots [2,3,5] mem after)
    (fixed : value push sh = sh) (stable : (gates gate).Fixed)
    (size : xs.length = (sourceBody 79).arity) :
    ExtractCallback pin cfg₀ proof₀ sh gate.val (gates gate) (enter 79 after xs) := by
  have ref := Visitor.receiver (g := .extract) ops ready.ref
  have body := extract_tuple ops args ready idx
  have loaded := (args.cells gate).saved held
  have diff := args.apart.enter args.layout.outside loaded.1.config.outer
    (Parents.outer_push _) (show OuterRef proof₀ from loaded.2.outer)
  exact ⟨MachineCode.arg size ref,
    (mirror 79 _ xs _).trans (congrArg (value push) ((held.allocations _).trans ready.fields)),
    MachineCode.arg size body,(args.layout.saved held).enter fixed 79 xs,diff,loaded.enter stable 79 xs⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
