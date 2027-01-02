module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroRaw

@[expose] public section
/-! Follow the atomic branch of both zero-check sampling routines. -/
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
variable {ar : AtomicRows} {mode : Bool} {word : Nat}
def atomicMethod (coins : Bool) := if coins then 84 else 74
def atomicSlots (coins : Bool) : List Nat := if coins then [1,2,3] else [1,2]
def atomicDest (coins : Bool) := if coins then 4 else 3

theorem Resumes.atomic (mode : Bool)
    (ran : Resumes machine (atomicMethod mode) post stop (some 0) mem start)
    (select : Records machine (atomicMethod mode) 0 (quietRead atomicFlag)) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots (atomicSlots mode) mem m ∧
      Resumes machine (atomicMethod mode) post stop (some 3) m mid := by
  obtain ⟨mid,m,_,ev,step,same,tail⟩ :=
    ran.pure_call (d := atomicDest mode) (fn := 2045) (pc := some 2) select
      (by cases mode <;> decide +kernel) (by cases mode <;> exact fun _ => rfl)
  have flag : m (.localSlot (atomicDest mode)) = .bits 1 :=
    step.stored.trans (Option.some.inj step.answer).symm
  obtain ⟨_,save,rest⟩ :=
    tail.local_step (test := SavedSlots (atomicSlots mode) m) (pc := some 3) (by
      intro _ _
      rw [←overwrite flag]
      cases mode <;> exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩)
  exact ⟨_,_,same,(step.kept (by cases mode <;> decide +kernel)
    (by cases mode <;> decide)).trans save,rest⟩

theorem Resumes.expect_size
    (ran : Resumes machine i post stop (some j) mem start)
    (expect : Records machine i j (quietRead expectWord))
    (sig : producer i j = some (d,2046)) (next : ∀ m, nextBlock machine i j m = some pc)
    (slot : mem (.localSlot src) = boundedWord n)
    (take : Parents.carries i j 0 src = true)
    (early : (source i j).any (fun b => b.body.all (Loop.Wiring.Scratch.operation [src])) = true)
    (safe : Parents.keeps keep i j = true)
    (diff : d ∉ keep) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots keep mem m ∧ n < 2^64 ∧
      m (.localSlot d) = .bits n ∧ Resumes machine i post stop pc m mid := by
  obtain ⟨mid,m,b,e,step,same,tail⟩ := ran.pure_call expect sig next
  have before := step.ops.kept early
  obtain ⟨bound,result⟩ := step.expect_word ((step.moved _ _ take).trans
    (congrArg some ((before.slot_eq List.mem_cons_self).trans slot)))
  exact ⟨mid,m,same,step.kept safe diff,bound,result,tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
