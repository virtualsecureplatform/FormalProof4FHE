module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroReader

@[expose] public section
/-! Retain the actual memory and a silent step when a checked method reads the heap. -/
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
variable {ns₀ : List Nat} {coins lines : List Datum} {nonce : Nat}
theorem Resumes.pure_call
    (ran : Resumes machine i post stop (some j) mem start)
    (record : Records machine i j (quietRead f)) (sig : producer i j = some (d,fn))
    (next : ∀ m, nextBlock machine i j m = some pc) :
    ∃ mid after m ev, PureStep i j d f mem after m ev ∧ SameSession start mid [] ∧
      Resumes machine i post stop pc after mid := by
  obtain ⟨_,_,_,run⟩ := ran
  cases run with
  | @cons p ps valid tail =>
    obtain ⟨_,_,_,sent,_,_⟩ := Loop.produced sig valid rfl
    obtain ⟨_,⟨_,_,rfl⟩,emitted,closed⟩ := record _ _ _ _ _ sent
    obtain ⟨m,e,view⟩ := pure_step ⟨p,_,_,valid,rfl,rfl,rfl⟩ (recorded_read record) sig
    rw [next_block valid rfl (next _)] at tail
    exact ⟨_,_,m,e,view,⟨emitted,closed⟩,_,_,_,tail⟩

theorem PureStep.checked_word {op : Nat → Nat → Nat}
    (step : PureStep i j d (checkedWord op) mem after m ev)
    (left : ev.request.values[0]? = some (.bits num)) (right : ev.request.values[1]? = some (.bits n)) :
    after (.localSlot d) = boundedWord (op num n) := by
  rw [step.stored]
  have eval := step.answer
  generalize ev.request.values = args at left right eval
  unfold checkedWord at eval
  split at eval <;> try contradiction
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq,Datum.bits.injEq] at left right
  rw [left,right] at eval
  exact (Option.some.inj eval).symm

theorem PureStep.expect_word
    (step : PureStep i j d expectWord mem after m ev)
    (left : ev.request.values[0]? = some (boundedWord n)) :
    n < 2^64 ∧ after (.localSlot d) = .bits n := by
  rw [step.stored]
  have eval := step.answer
  generalize ev.request.values = args at left eval
  unfold expectWord at eval
  split at eval <;> try contradiction
  simp only [List.getElem?_cons_zero,boundedWord,Option.some.injEq] at left
  split at left
  case isFalse => cases left
  simp only [Datum.data.injEq,List.cons.injEq,Datum.bits.injEq,true_and,and_true] at left
  rw [left] at eval
  exact ⟨by assumption,(Option.some.inj eval).symm⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
