module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFactorReady

@[expose] public section
/-! Track a full vector argument through a read-only slice call and its result write. -/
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
theorem PureStep.view_at
    (call : PureStep i j d derefVec mem after m ev)
    (ref : ev.request.values[0]? = some (.pointer ptr none))
    (loaded : ptr.load ev.taken = some (.vector rows)) :
    after (.localSlot d) = endView ptr rows := by
  obtain ⟨rs,cell,ans⟩ := vector_argument call.answer ref
  cases Datum.vector.inj (Option.some.inj (cell.symm.trans loaded))
  exact call.stored.trans ans

theorem PureStep.after_locals (call : PureStep i j d f mem after m ev)
    (safe : keepsArgs keep i j = true) (diff : d ∉ keep) :
    SavedSlots keep m after := by
  rw [call.post]
  exact (call.arguments _ safe).write _ diff

def factorRoot (d : Nat) := Addr.root (.localSlot d)

theorem factor_load (eq : mem (.localSlot d) = .vector rows) :
    (factorRoot d).load mem = some (.vector rows) := by
  rw [factorRoot,Addr.load,eq]
  rfl

theorem factor_query (eq : mem (.localSlot (endSlot solo)) = subclaimCell rows expected equality) :
    (factorPoint solo).load mem = some (.vector rows) := by
  rw [factorPoint,Addr.load,Addr.load,eq]
  rfl

theorem factor_direct_load
    (cfg : OuterRef cfg₀) (setup : cfg₀.load mem = some keyConfig)
    (a : mem (.localSlot 9) = .vector acc) (b : mem (.localSlot 10) = .vector masks)
    (c : mem (.localSlot 239) = subclaimCell rows expected equality)
    (packet₀ : mem (.allocation n) = packet)
    (data : extractionData api true packet values) (live : SavedSlots [9,10,239] mem after) :
    FactorData true cfg₀ (factorRoot 9) (factorRoot 10) (extractionAddr api n)
      acc masks rows values after :=
  ⟨(live.load cfg).trans setup,factor_load ((live.slot_eq (by decide)).trans a),
    factor_load ((live.slot_eq (by decide)).trans b),
    factor_query ((live.slot_eq (by decide)).trans c),
    data n after ((live.allocations n).trans packet₀)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
