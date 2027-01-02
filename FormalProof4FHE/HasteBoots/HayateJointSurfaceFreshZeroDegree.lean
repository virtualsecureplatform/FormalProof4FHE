module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroInstall

@[expose] public section
/-! Recover checked and reduced shapes from the operands of the two read-only calls. -/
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
open HayateRustMir (Callee)
variable {flag : Bool} {D : Type} {mark : D} {v₁ : Datum}
open Loop.Wiring (front)
variable {batch : ShapeOperations} {degree : Option Nat} {small : Datum}
    {labelPtr msg : Addr} {bytes : Bytes} {put : Datum → Option Bytes}
theorem Resumes.validate
    (ran : Resumes machine i post stop (some j) mem start)
    (record : Records machine i j (quietRead batch.degree))
    (sig : producer i j = some (d,741)) (next : ∀ m, nextBlock machine i j m = some pc)
    (wire : Wired i j mem [.pointer ptr none] keep)
    (read : ptr.load (taken i j mem) = some sh) :
    ∃ mid degree, batch.validate sh = some degree ∧ SameSession start mid [] ∧
      Resumes machine i post stop pc (replace (taken i j mem) (.localSlot d) (degreeReply degree))
        mid := by
  obtain ⟨mid,_,v,_,result,same,rfl,rest⟩ := ran.read record sig next wire
  simp only [ShapeOperations.degree,inspectShared,borrowOne,read,Option.bind_eq_bind,
    Option.bind_some] at result
  obtain ⟨degree,eq,rfl⟩ := Option.map_eq_some_iff.mp result
  exact ⟨mid,degree,eq,same,rest⟩

theorem Resumes.reduce_shape
    (ran : Resumes machine i post stop (some j) mem start)
    (record : Records machine i j (quietRead batch.lower))
    (sig : producer i j = some (d,1444)) (next : ∀ m, nextBlock machine i j m = some pc)
    (wire : Wired i j mem [.pointer ptr none] keep)
    (read : ptr.load (taken i j mem) = some sh) :
    ∃ mid lower, batch.reduced sh = some lower ∧ SameSession start mid [] ∧
      Resumes machine i post stop pc (replace (taken i j mem) (.localSlot d) lower) mid := by
  obtain ⟨mid,_,v,_,result,same,rfl,rest⟩ := ran.read record sig next wire
  simp only [ShapeOperations.lower,inspectShared,borrowOne,read,Option.bind_eq_bind,
    Option.bind_some] at result
  exact ⟨mid,v,result,same,rest⟩

theorem Resumes.no_failure (ran : Resumes lib i post y pc mem x)
    (clean : lib.cleanup = Parents.discard) (top : i < count) (ok : passed i post)
    (check : MachineCode.checked i = true) (code : cleanupCode i pcs = true)
    (bad : rejectedDest i pcs (nextPC pc) = true) : False := by
  obtain ⟨_,_,_,run⟩ := ran
  exact cannot_reject run clean top ok check code bad

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
