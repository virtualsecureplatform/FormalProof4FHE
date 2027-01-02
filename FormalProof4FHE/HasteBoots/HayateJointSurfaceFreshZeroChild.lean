module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroCoins

@[expose] public section
/-! Expose a nested Rust frame with its exact entry, exit, effects and continuation. -/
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
variable {gas stack : Nat} {tx shape₀ proof : Addr} {xs₀ : List Datum}
    {inner outer : Heap} {core₀ : Datum} {ν : S}
structure InnerCall (lib : Imports S) (i j k d : Nat) (mem after : Heap)
    (x y : S) (ev : Receipt) (post : Heap) : Prop where
  prepared : ∃ m, PreparedAt i j mem m ev
  sent : front i j mem = some (ev.request.values,ev.taken)
  frame : ∃ gas stack, Frame lib gas stack k x ev.taken ev.request.values post ev.answer y
  changed : effects ev.taken ev.request.values ev.answer.changes = some ev.written
  placed : after = replace ev.written (.localSlot d) ev.answer.value

theorem Resumes.child_call
    (ran : Resumes lib i post y (some j) mem x)
    (sig : childDest i j = some (k,d)) (next : ∀ m, nextBlock lib i j m = some pc) :
    ∃ mid after ev inner, InnerCall lib i j k d mem after x mid ev inner ∧
      Resumes lib i post y pc after mid := by
  obtain ⟨fuel,depth,ps,run⟩ := ran
  obtain ⟨p,_,_,rfl,rfl,rfl,valid,tail⟩ := passage_head run
  simp only [childDest,valid.hit,Option.bind_eq_bind,Option.bind_some] at sig
  have called := valid.called
  cases event : p.event with
  | none =>
    rw [event] at called
    have no := called.absent.1
    cases eq : p.raw.exit <;> rw [eq] at no sig <;> contradiction
  | some ev =>
    rw [event] at called
    obtain ⟨⟨_,_,exit⟩,call⟩ := called.visible
    rw [exit] at sig
    obtain ⟨⟨_,inner,child⟩,_⟩ := child_invocation sig call
    have leave := valid.leaves
    rw [exit,HayateRustUllbcExit.leave] at leave
    have frame := (Prod.mk.inj (Option.some.inj leave)).2
    rw [next_block valid rfl (next _)] at tail
    refine ⟨_,_,ev,inner,⟨prepared_at valid rfl event,?_,⟨_,_,child⟩,call.changed,?_⟩,_,_,_,tail⟩
    · simp only [front,valid.hit,Option.bind_eq_bind,Option.bind_some,exit,valid.localRun,call.prepared]
      rfl
    have save := call.placed
    change childSignature i p.number ev.inv = some (k,d) at sig
    unfold childSignature at sig
    split at sig <;> try contradiction
    rename_i slot ty pos
    rw [pos] at save
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp sig
    cases eq
    rw [←frame]
    exact (Option.some.inj save).symm

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
