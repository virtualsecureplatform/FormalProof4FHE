module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndSelect

@[expose] public section
/-! Keep the gate-specific vector, scalar, proof and setup cells distinct from the local query. -/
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
structure OuterRead (ptr : Addr) (v : Datum) (mem : Heap) : Prop where
  outer : OuterRef ptr
  read : ptr.load mem = some v

theorem OuterRead.saved (cell : OuterRead ptr v mem) (live : SavedSlots keep mem after) :
    OuterRead ptr v after := ⟨cell.outer,(live.load cell.outer).trans cell.read⟩

theorem OuterRead.away (cell : OuterRead ptr v mem) (r : Datum)
    (diff : base ptr ≠ some (.allocation n)) :
    OuterRead ptr v (replace mem (.allocation n) r) :=
  ⟨cell.outer,(load_away_key diff _).trans cell.read⟩

structure BatchRow (cfg table proof : Addr) (n : Nat) (acc masks : List Datum)
    (scalar : Nat) (values : List Datum) (mem : Heap) : Prop where
  config : OuterRead cfg keyConfig mem
  ends : OuterRead (extractColumn table 0 n) (.vector acc) mem
  mask : OuterRead (extractColumn table 1 n) (.vector masks) mem
  body : OuterRead (extractColumn table 2 n) (.data 5 none [.bits scalar]) mem
  proofValueAt : OuterRead (proofValue proof n) (.vector values) mem

theorem BatchRow.saved
    (row : BatchRow cfg₀ tablePtr proof₀ n acc masks scalar values mem)
    (live : SavedSlots keep mem after) :
    BatchRow cfg₀ tablePtr proof₀ n acc masks scalar values after :=
  ⟨row.config.saved live,row.ends.saved live,row.mask.saved live,row.body.saved live,
    row.proofValueAt.saved live⟩

theorem BatchRow.inputs
    (row : BatchRow cfg₀ tablePtr proof₀ n acc masks scalar values mem)
    (claim : mem (.localSlot 9) = subclaimCell rows expected equality) :
    FactorData false cfg₀ (extractColumn tablePtr 0 n) (extractColumn tablePtr 1 n)
      (proofValue proof₀ n) acc masks rows values mem :=
  ⟨row.config.read,row.ends.read,row.mask.read,factor_query claim,row.proofValueAt.read⟩

structure BatchLocals (pack proof : Addr) (n : Nat) (mem : Heap) : Prop where
  gate : mem (.localSlot 3) = .bits n
  proof : mem (.localSlot 5) = .pointer proof none
  shape : mem (.localSlot 6) = .pointer (layoutField pack 0) none
  cfg : mem (.localSlot 7) = .pointer (layoutField pack 1) none
  data : mem (.localSlot 8) = .pointer (layoutField pack 2) none

theorem BatchLocals.saved (current : BatchLocals pack₀ proof₀ n mem)
    (live : SavedSlots [3,5,6,7,8] mem after) :
    BatchLocals pack₀ proof₀ n after :=
  ⟨(live.slot_eq (by decide)).trans current.gate,(live.slot_eq (by decide)).trans current.proof,
    (live.slot_eq (by decide)).trans current.shape,(live.slot_eq (by decide)).trans current.cfg,
    (live.slot_eq (by decide)).trans current.data⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
