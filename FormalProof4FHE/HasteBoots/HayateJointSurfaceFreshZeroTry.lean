module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroLocalRow

@[expose] public section
/-! The Rust Try::branch call transfers a nonzero result into an explicit break arm. -/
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
variable {alg : FirstOperations} {mix sample fst : List Datum} {pair : Datum × Datum}
    {z : Except Unit (Datum × Datum)} {lines₀ : List Datum}
variable {putLine : List Datum → Option Bytes} {claimRows : List Datum}
variable {lane : Nat} {evals : List Datum} {evalPtr expPtr : Addr}
open HayateRustUllbcHeap (address)
open HayateRustUllbcRvalue (borrow)
variable {arith : LaneOperations}
variable {inv : HayateRustUllbc.Invocation} {req : Request} {current updated : Heap}
    {index₀ : Nat} {question : List Datum} {result₀ : Datum}
variable {updateRound : RoundValues} {rounds query targets : List Datum} {roundPtr : Addr}
variable {rs : List (List Datum)} {u₀ : List Token} {pair₀ : Datum × Datum}
open HayateRustUllbcEval (tagOrBits)

def trySignature (i j : Nat) (inv : HayateRustUllbc.Invocation) : Option (Nat × Nat) :=
  match inv.dest,inv.func,inv.args.head?.bind HayateRustUllbc.Operand.direct with
  | .slot d _,.direct fn _,some s =>
    match implementation i j (.direct fn),Results.lookup inv.func with
    | none,some (_, .branch ..) => some (s,d)
    | _,_ => none
  | _,_,_ => none

def tryAt (i j : Nat) : Option (Nat × Nat) := do
  let block ← source i j
  let .call inv .. := block.exit | none
  trySignature i j inv

theorem try_break {output : Datum} {payload : HayateRustUllbcResult.Payload} {srcTy flow residual : Nat}
    (ran : Results.evaluate payload id (.branch srcTy flow residual) mem (v :: xs) = some output)
    (bad : tagOrBits v ≠ some 0) :
    ∃ fields, output = Datum.data flow (some 1) fields := by
  obtain ⟨z,read,eval⟩ := Option.bind_eq_some_iff.mp ran
  change Results.unpack srcTy v = some z at read
  unfold Results.unpack at read
  split at read
  · exact (bad rfl).elim
  · split at read <;> try contradiction
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp read
    cases xs
    · exact ⟨_,(Option.some.inj eval).symm⟩
    contradiction
  contradiction

theorem try_failed
    (sig : trySignature i j inv = some (src,dst))
    (bad : tagOrBits (mem (.localSlot src)) ≠ some 0)
    (ok : InvocationAt (handler lib fuel depth) i j x mem inv req current ans updated after y) :
    ∃ flow fields, after (.localSlot dst) = .data flow (some 1) fields := by
  obtain ⟨arg,_,_,resolved,_⟩ := HayateRustUllbcCall.prepared ok.prepared
  unfold trySignature at sig
  split at sig
  · rename_i target slotTy id name source dest func head
    rw [func,HayateRustUllbcCall.resolve] at resolved
    have eq := (Prod.mk.inj (Option.some.inj resolved)).1.symm
    split at sig
    · rename_i ident srcTy flow residual other lookup
      cases Option.some.inj sig
      have invoked := ok.called
      rw [handler,MachineCode.dispatch,eq,other,arg,lookup] at invoked
      obtain ⟨out,ran,done⟩ := Option.map_eq_some_iff.mp invoked
      obtain ⟨input,rest,_,values,_,_⟩ := Results.result_tag ran
      have same := Results.receiver_value head ok.prepared func values
      rw [values,←same] at ran
      obtain ⟨fields,result⟩ := try_break ran bad
      have placed := ok.placed
      rw [dest] at placed
      have store : replace updated (.localSlot dst) ans.value = after := Option.some.inj placed
      rw [←store,root_eq,←(Prod.mk.inj done).1]
      exact ⟨_,fields,result⟩
    contradiction
  contradiction

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
