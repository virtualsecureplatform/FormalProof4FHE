module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndTable

@[expose] public section
/-! Prove that each indexed output column uses the gate number passed to the callback. -/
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
theorem BatchLayout.index_ends
    (layout : BatchLayout pack₀ cfg₀ tablePtr sh mem)
    (ref : mem (.localSlot 8) = .pointer (layoutField pack₀ 2) none)
    (idx : mem (.localSlot 3) = .bits n)
    (obs : PureStep 79 11 34 vecIndex mem after m ev) :
    after (.localSlot 34) = .pointer (extractColumn tablePtr 0 n) none := by
  have ptr : m (.localSlot 35) = .pointer (tablePtr.field (.tuple 4) 0) none := by
    apply copy_through (src := 8) (off := 19) (len := 1) (tmp := 79) (tmpTy := 65087)
      (bb := false) (place := .deref (.slot 8 65063) 110198) (v := .pointer tablePtr none) obs.ops rfl rfl
    · exact fun _ kept => outer_operand ref layout.outside layout.data kept _ _
    exact fun _ => rfl
  have key := copied_slot (dst := 36) (off := 22) obs.ops idx rfl rfl
  exact obs.index_at ((obs.moved 0 35 rfl).trans (congrArg some ptr))
    ((obs.moved 1 36 rfl).trans (congrArg some key))

theorem BatchLayout.index_masks
    (layout : BatchLayout pack₀ cfg₀ tablePtr sh mem)
    (ref : mem (.localSlot 8) = .pointer (layoutField pack₀ 2) none)
    (idx : mem (.localSlot 3) = .bits n)
    (obs : PureStep 79 19 41 vecIndex mem after m ev) :
    after (.localSlot 41) = .pointer (extractColumn tablePtr 1 n) none := by
  have ptr : m (.localSlot 42) = .pointer (tablePtr.field (.tuple 4) 1) none := by
    apply copy_through (src := 8) (off := 8) (len := 1) (tmp := 80) (tmpTy := 65088)
      (bb := false) (place := .deref (.slot 8 65063) 110199) (v := .pointer tablePtr none) obs.ops rfl rfl
    · exact fun _ kept => outer_operand ref layout.outside layout.data kept _ _
    exact fun _ => rfl
  have key := copied_slot (dst := 43) (off := 11) obs.ops idx rfl rfl
  exact obs.index_at ((obs.moved 0 42 rfl).trans (congrArg some ptr))
    ((obs.moved 1 43 rfl).trans (congrArg some key))

theorem BatchLayout.index_bodies
    (layout : BatchLayout pack₀ cfg₀ tablePtr sh mem)
    (ref : mem (.localSlot 8) = .pointer (layoutField pack₀ 2) none)
    (idx : mem (.localSlot 3) = .bits n)
    (obs : PureStep 79 26 45 vecIndex mem after m ev) :
    after (.localSlot 45) = .pointer (extractColumn tablePtr 2 n) none := by
  have ptr : m (.localSlot 46) = .pointer (tablePtr.field (.tuple 4) 2) none := by
    apply copy_through (src := 8) (off := 5) (len := 1) (tmp := 81) (tmpTy := 65089)
      (bb := false) (place := .deref (.slot 8 65063) 110200) (v := .pointer tablePtr none) obs.ops rfl rfl
    · exact fun _ kept => outer_operand ref layout.outside layout.data kept _ _
    exact fun _ => rfl
  have key := copied_slot (dst := 47) (off := 8) obs.ops idx rfl rfl
  exact obs.index_at ((obs.moved 0 46 rfl).trans (congrArg some ptr))
    ((obs.moved 1 47 rfl).trans (congrArg some key))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
