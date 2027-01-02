module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFactorAccepted

@[expose] public section
/-! Represent the direct shape local and the batch callback's borrowed shape in one invariant. -/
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
def checkShape (solo : Bool) := if solo then 234 else 6
def checkRoots (solo : Bool) := [endSlot solo,checkShape solo]
def readFactorsAt (solo : Bool) := if solo then 224 else 35
def callCheckAt (solo : Bool) := if solo then 228 else 39
def checkRowRef (solo : Bool) := if solo then 286 else 69
def checkSubRef (solo : Bool) := if solo then 282 else 66
def checkShapeRef (solo : Bool) := if solo then 283 else 67

def HeldShape (solo : Bool) (mem : Heap) (sh : Datum) :=
  if solo then mem (.localSlot 234) = sh ∧ sh.present = some sh
  else ∃ p, mem (.localSlot 6) = .pointer p none ∧ OuterRef p ∧ p.load mem = some sh

structure PreCheck (solo : Bool) (mem : Heap) (sh sub : Datum) : Prop where
  claim : mem (.localSlot (endSlot solo)) = sub
  loaded : sub.present = some sub
  shape : HeldShape solo mem sh

theorem PreCheck.kept (before : PreCheck solo mem sh sub₀)
    (held : SavedSlots (checkRoots solo) mem after) : PreCheck solo after sh sub₀ := by
  refine ⟨(held.slot_eq List.mem_cons_self).trans before.claim,before.loaded,?_⟩
  have ready := before.shape
  cases solo
  · obtain ⟨p,arg,out,load⟩ := (show ∃ p, mem (.localSlot 6) = .pointer p none ∧
      OuterRef p ∧ p.load mem = some sh from ready)
    exact show ∃ p, after (.localSlot 6) = .pointer p none ∧ OuterRef p ∧ p.load after = some sh from
      ⟨p,(held.slot_eq (by decide)).trans arg,out,(held.load out).trans load⟩
  simp only [HeldShape,ite_true] at ready ⊢
  exact ⟨(held.slot_eq (by decide)).trans ready.1,ready.2⟩

theorem PreCheck.through (before : PreCheck solo mem sh sub₀) (safe : Storage lib)
    (steps : Walk lib (endMethod solo) pcs mem after)
    (code : pcs.all (plainBlock (checkRoots solo) (endMethod solo)) = true) :
    PreCheck solo after sh sub₀ := by
  have saved := safe.walk (by cases solo <;> rfl) steps code
  cases solo
  · exact before.kept saved.kept
  have ready := before.shape
  simp only [HeldShape,ite_true] at ready
  refine ⟨(saved.slot List.mem_cons_self).trans before.claim,before.loaded,?_⟩
  simp only [HeldShape,ite_true]
  exact ⟨(saved.slot (by decide)).trans ready.1,ready.2⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
