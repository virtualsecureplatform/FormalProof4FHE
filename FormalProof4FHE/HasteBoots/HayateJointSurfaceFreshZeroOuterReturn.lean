module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroOuterExtend

@[expose] public section
/-! Assemble the exact product subclaim and follow it through the four Rust drops. -/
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
variable {branchPC₀ badPC : Nat}
variable {checkRows : CheckRows} {hookPtr claimPtr : Addr} {shapeData : Datum} {rs₁ : List (List Datum)}
    {txPtr : Addr} {input₁ encoded result : Datum} {packed₁ : Addr} {claims : List Datum}
variable {outerOps : OuterOperations} {points₀ sum₀ : List Datum} {a₁₀ a₂₀ a₃₀ : Datum}
    {first₀ : List Datum} {eqRow : List Datum} {ℓ : Nat} {q₁ q₂ q₃ : Datum}
open Parents (atCell handle uninit freshBox boxTarget)
open HayateRustUllbcStore (store)
def zeroResult (query expected eqRow : List Datum) :=
  okValue 336 (.data 333 none [.vector query,.vector expected,.vector eqRow])

theorem outer_return
    (clean : lib.cleanup = Parents.discard)
    (points : mem (.localSlot 90) = .vector query)
    (sub : mem (.localSlot 56) = partialQuery expected)
    (eqs : mem (.localSlot 76) = .vector eqRow)
    (ran : Resumes lib 29 post y (some 84) mem x) :
    post (.localSlot 0) = zeroResult query expected eqRow ∧ y = x := by
  obtain ⟨m₁,ops₁,a⟩ :=
    ran.discard_slot (k := 86) (d := 31) (ty := 1458) (dropId := 338) (unwind := 37) clean rfl
  obtain ⟨m₂,ops₂,b⟩ :=
    a.discard_slot (k := 87) (d := 30) (ty := 1458) (dropId := 338) (unwind := 41) clean rfl
  obtain ⟨m₃,ops₃,c⟩ :=
    b.discard_slot (k := 88) (d := 26) (ty := 1459) (dropId := 487) (unwind := 1) clean rfl
  obtain ⟨m₄,ops₄,rest⟩ :=
    c.discard_slot (k := 90) (d := 4) (ty := 30234) (dropId := 2038) (unwind := 3) clean rfl
  obtain ⟨ret,rfl⟩ := rest.returns_value (v := m₄ (.localSlot 0)) rfl rfl
  have r₄ : m₄ (.localSlot 0) = m₃ (.localSlot 0) :=
    (ops₄.kept (keep := [0]) (by decide +kernel)).slot_eq List.mem_cons_self
  have r₃ : m₃ (.localSlot 0) = m₂ (.localSlot 0) :=
    (ops₃.kept (keep := [0]) (by decide +kernel)).slot_eq List.mem_cons_self
  have r₂ : m₂ (.localSlot 0) = m₁ (.localSlot 0) :=
    (ops₂.kept (keep := [0]) (by decide +kernel)).slot_eq List.mem_cons_self
  rw [ret,r₄,r₃,r₂]
  refine ⟨?_,rfl⟩
  have done : runLocals 29 84 mem = some m₁ := by
    obtain ⟨_,hit,steps⟩ := ops₁
    rw [runLocals,hit,Option.bind_some]
    exact steps
  rw [←overwrite points,←overwrite sub,←overwrite eqs] at done
  rw [←Option.some.inj done]
  rfl

theorem OuterCalls.finish
    (calls : OuterCalls machine outerOps) (clean : machine.cleanup = Parents.discard)
    (item : mem (.localSlot 29) = matrixPair pair)
    (sub : mem (.localSlot 56) = packedData query expected)
    (eqs : mem (.localSlot 76) = .vector eqRow)
    (ran : Resumes machine 29 post stop (some 78) mem start) :
    SameSession start stop [] ∧ post (.localSlot 0) =
      zeroResult (matrixPair pair :: query) expected eqRow := by
  obtain ⟨_,_,first,head₀,left,right,tail⟩ := calls.singleton_query item ran
  obtain ⟨_,_,same,points,row,moved,rest⟩ := calls.extend_query head₀ (left.trans sub) tail
  obtain ⟨out,rfl⟩ := outer_return clean points row (moved.trans (right.trans eqs)) rest
  exact ⟨first.silent same,out⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
