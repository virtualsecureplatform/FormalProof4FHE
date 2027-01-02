module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFactorAddress

@[expose] public section
/-! Prove that the shared references prepared for the final check denote the same shape and zero subclaim. -/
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
def shapeLoan (solo : Bool) (mem : Heap) :=
  if solo then localPointer 234 else mem (.localSlot 6)

def keptRows (solo : Bool) := factorSlot solo :: checkRoots solo

theorem PreCheck.loans (ready : PreCheck solo mem sh sub₀)
    (saved : SavedSlots (keptRows solo) mem after) :
    borrowOne after (localPointer (endSlot solo)) = some sub₀ ∧
    borrowOne after (shapeLoan solo mem) = some sh := by
  constructor
  · change (after (.localSlot (endSlot solo))).present = _
    rw [saved.slot_eq (by simp [keptRows,checkRoots]),ready.claim,ready.loaded]
  have data := ready.shape
  cases solo
  · simp only [HeldShape,Bool.false_eq_true,ite_false] at data
    obtain ⟨p,ref,out,load⟩ := data
    rw [shapeLoan,ite_eq_right (by decide),ref]
    exact (saved.load out).trans load
  simp only [HeldShape,ite_true] at data
  change (after (.localSlot 234)).present = _
  rw [saved.slot_eq (by decide),data.1,data.2]

theorem PreCheck.row_wire (ready : PreCheck solo mem sh sub₀) :
    Wired (endMethod solo) (readFactorsAt solo) mem
      [localPointer (factorSlot solo)] (keptRows solo) ∧
    (taken (endMethod solo) (readFactorsAt solo) mem) (.localSlot (checkSubRef solo)) =
      localPointer (endSlot solo) ∧
    (taken (endMethod solo) (readFactorsAt solo) mem) (.localSlot (checkShapeRef solo)) =
      shapeLoan solo mem := by
  cases solo
  · have data := ready.shape
    simp only [HeldShape,Bool.false_eq_true,ite_false] at data
    obtain ⟨p,ref,_⟩ := data
    rw [←overwrite ref]
    exact ⟨⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩,rfl,rfl⟩
  exact ⟨⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩,rfl,rfl⟩

def factorView (solo : Bool) (answers : List Datum) :=
  Datum.pointer (.root (.localSlot (factorSlot solo))) (some answers.length)

theorem PreCheck.row_refs (ready : PreCheck solo mem sh sub₀) (methods : FactorMethods lib checks)
    (rows : mem (.localSlot (factorSlot solo)) = .vector answers)
    (tr : Transition lib (endMethod solo) (readFactorsAt solo) mem after) :
    SavedSlots (keptRows solo) mem after ∧
    after (.localSlot (checkSubRef solo)) = localPointer (endSlot solo) ∧
    after (.localSlot (checkShapeRef solo)) = shapeLoan solo mem ∧
    after (.localSlot (checkRowRef solo)) = factorView solo answers := by
  obtain ⟨wire,first,second⟩ := ready.row_wire
  have reader : ReadOnlyAt lib (endMethod solo) (readFactorsAt solo) derefVec := by
    cases solo
    · exact methods.batchRows
    exact methods.rows
  have load := (wire.saved.slot_eq List.mem_cons_self).trans rows
  have call : derefVec (taken (endMethod solo) (readFactorsAt solo) mem) [localPointer (factorSlot solo)] =
      some (factorView solo answers) := by
    simp only [derefVec,Loop.StdLib.sliceView,localPointer,Addr.load,load]
    rfl
  have out := reader.post_heap (d := checkRowRef solo) (fn := 178)
    tr (by cases solo <;> rfl) wire.args_eq call
  rw [out]
  refine ⟨wire.saved.write _ (by cases solo <;> decide),?_,?_,root_eq _ _ _⟩
  · exact (away (by cases solo <;> decide)).trans first
  exact (away (by cases solo <;> decide)).trans second

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
