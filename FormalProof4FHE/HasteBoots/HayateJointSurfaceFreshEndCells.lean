module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndChecked

@[expose] public section
/-! Describe one public terminal row and its submitted zero proof at the switch boundary. -/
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
structure TerminalCell where
  acc : List Datum
  mask : List Datum
  body : Nat
  zero : Datum
  values : List Datum

def TerminalCell.bodyCell (g : TerminalCell) := Datum.data 5 none [.bits g.body]
def TerminalCell.extraction (g : TerminalCell) (opening : Datum) :=
  Datum.data 83 none [g.zero,.vector g.values,opening]

def TerminalCell.arguments (g : TerminalCell) (num width : Nat) (rows : List Datum) :=
  factorList num width g.acc g.mask g.body rows g.values

structure TerminalCell.Fixed (g : TerminalCell) : Prop where
  endpoints : g.acc.map (value push) = g.acc
  masks : g.mask.map (value push) = g.mask
  active : g.zero.present = some g.zero
  proof : value push g.zero = g.zero
  results : g.values.map (value push) = g.values

def zeroAddress (api : Surface) (n : Nat) :=
  (batchVector api true n).field (.adt 83 none) 0

structure TerminalCell.Single (g : TerminalCell)
    (api : Surface) (packet : Datum) (fields₀ : HeaderData) : Prop where
  acc : fields₀.ends true = .vector g.acc
  mask : fields₀.outMasks true = .vector g.mask
  body : fields₀.outBodies true = g.bodyCell
  zero : InHeaderPacket packet (zeroAddress api) g.zero
  values : extractionData api true packet g.values

structure TerminalCell.Indexed (g : TerminalCell)
    (fields₀ : HeaderData) (endRows : List Datum) (n : Nat) : Prop where
  acc : fields₀.endpoints[n]? = some (.vector g.acc)
  mask : fields₀.masks[n]? = some (.vector g.mask)
  body : fields₀.bodies[n]? = some g.bodyCell
  proof : ∃ opening, endRows[n]? = some (g.extraction opening)

def TerminalCell.Loaded (g : TerminalCell) (cfg table proof : Addr) (n : Nat) (mem : Heap) :=
  BatchRow cfg table proof n g.acc g.mask g.body g.values mem ∧
  OuterRead (proofZero proof n) g.zero mem

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
