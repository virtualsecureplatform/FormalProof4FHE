module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndRow

@[expose] public section
/-! Show that the indexed endpoint, mask and proof borrows cover their entire vectors. -/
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
theorem PureStep.outer_view
    (call : PureStep i j d derefVec mem after m ev)
    (ref : ev.request.values[0]? = some (.pointer ptr none))
    (data : OuterRead ptr (.vector rows) mem)
    (holds : Parents.keeps [] i j = true) :
    after (.localSlot d) = endView ptr rows :=
  call.view_at ref (data.saved (call.saved [] holds)).read

theorem read_batch_ends
    (call : PureStep 79 15 31 derefVec mem after m ev)
    (ref : mem (.localSlot 34) = .pointer ptr none)
    (data : OuterRead ptr (.vector rows) mem) :
    after (.localSlot 31) = endView ptr rows := by
  have sent : m (.localSlot 32) = .pointer ptr none := by
    apply call.ops.extract (lo := 2) (len := 2) ref rfl
    intro _ eq
    rw [←overwrite eq]
    rfl
  exact call.outer_view ((call.moved 0 32 rfl).trans (congrArg some sent)) data rfl

theorem read_batch_mask
    (call : PureStep 79 24 38 derefVec mem after m ev)
    (ref : mem (.localSlot 41) = .pointer ptr none)
    (data : OuterRead ptr (.vector rows) mem) :
    after (.localSlot 38) = endView ptr rows := by
  have sent : m (.localSlot 39) = .pointer ptr none := by
    apply call.ops.extract (lo := 2) (len := 2) ref rfl
    intro _ eq
    rw [←overwrite eq]
    rfl
  exact call.outer_view ((call.moved 0 39 rfl).trans (congrArg some sent)) data rfl

theorem read_batch_values
    (call : PureStep 79 29 53 derefVec mem after m ev)
    (ref : mem (.localSlot 56) = .pointer ptr none)
    (data : OuterRead (ptr.field (.adt 83 none) 1) (.vector rows) mem) :
    after (.localSlot 53) = endView (ptr.field (.adt 83 none) 1) rows := by
  have sent : m (.localSlot 54) = .pointer (ptr.field (.adt 83 none) 1) none := by
    apply call.ops.extract (lo := 2) (len := 2) ref rfl
    intro _ eq
    rw [←overwrite eq]
    rfl
  exact call.outer_view ((call.moved 0 54 rfl).trans (congrArg some sent)) data rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
