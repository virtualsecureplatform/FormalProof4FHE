module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroOuterPoints

@[expose] public section
/-! Borrow the actual mixing vector and the query field of the returned packed subclaim. -/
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
theorem EqualityInput.mix_view
    (args : EqualityInput points₀ mix pair query expected mem)
    (view : mem (.localSlot 79) = localView 26 points₀)
    (calls : OuterCalls machine outerOps)
    (ran : Resumes machine 29 post stop (some 70) mem start) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots (77 :: equalityKeep) mem m ∧
      m (.localSlot 78) = localView 26 points₀ ∧ m (.localSlot 83) = localView 30 mix ∧
      Resumes machine 29 post stop (some 74) m mid := by
  have first : front 29 70 mem = lastFront 29 70 0 mem := rfl
  have step₀ := front_step (i := 29) (j := 70) (off := 0)
    (by intro b hit; cases hit; rfl)
    (borrow_run (dst := 78) (a := 48877) (b := 11274) (c := 533) (e := 20288) view)
  have eq := first.trans step₀
  have wire : Wired 29 70 mem [localPointer 30] (77 :: equalityKeep) := by
    constructor <;> rw [taken,eq]
    · rfl
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  have view : taken 29 70 mem (.localSlot 78) = localView 26 points₀ := by rw [taken,eq]; rfl
  obtain ⟨_,same,tail⟩ := ran.local_slice (d := 83) (fn := 73) (pc := some 74)
    calls.mix (by decide +kernel) (fun _ => rfl) wire (by decide) args.mixing
  exact ⟨_,_,same,wire.saved.write (d := 83) (localView 30 mix) (by decide),
    view,root_eq ..,tail⟩

def queryField := (Addr.root (.localSlot 56)).field (.adt 804 none) 0

theorem query_field
    (data : mem (.localSlot 56) = packedData query expected) :
    queryField.load mem = some (.vector query) := by
  rw [queryField,Addr.load,Addr.load,data]
  rfl

theorem EqualityInput.query_view
    (args : EqualityInput points₀ mix pair query expected mem)
    (view : mem (.localSlot 83) = localView 30 mix)
    (calls : OuterCalls machine outerOps)
    (ran : Resumes machine 29 post stop (some 74) mem start) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots (78 :: 77 :: equalityKeep) mem m ∧
      m (.localSlot 82) = localView 30 mix ∧ m (.localSlot 87) = endView queryField query ∧
      Resumes machine 29 post stop (some 77) m mid := by
  have first : front 29 74 mem = lastFront 29 74 0 mem := rfl
  have step₀ := front_step (i := 29) (j := 74) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 82) (a := 22346) (b := 1371) (c := 533) (e := 29605) view)
  have eq := first.trans step₀
  have wire : Wired 29 74 mem [.pointer queryField none] (78 :: 77 :: equalityKeep) := by
    constructor <;> rw [taken,eq]
    · rfl
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  have read : taken 29 74 mem (.localSlot 82) = localView 30 mix := by rw [taken,eq];rfl
  have data := query_field ((wire.saved.slot_eq (by decide)).trans args.sub)
  obtain ⟨_,same,tail⟩ := ran.vector_slice (d := 87) (fn := 413) (pc := some 77)
    calls.query (by decide +kernel) (fun _ => rfl) wire data
  exact ⟨_,_,same,wire.saved.write (d := 87) (endView queryField query) (by decide),read,root_eq ..,tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
