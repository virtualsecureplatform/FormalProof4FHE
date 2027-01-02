module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroOuterGuard

@[expose] public section
/-! Identify the fresh uninitialized query box and the local operands preserved at allocation. -/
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
theorem Resumes.observe
    (ran : Resumes machine i post stop (some j) mem start)
    (record : Records machine i j (quietRead f)) (sig : producer i j = some (d,fn))
    (next : ∀ m, nextBlock machine i j m = some pc)
    (wire : front i j mem = some (xs,m)) :
    ∃ mid v, f m xs = some v ∧ SameSession start mid [] ∧
      Resumes machine i post stop pc (replace m (.localSlot d) v) mid := by
  obtain ⟨_,_,_,run⟩ := ran
  cases run with
  | @cons p ps valid tail =>
    obtain ⟨ev,event,_,sent,placed,_⟩ := Loop.produced sig valid rfl
    obtain ⟨_,⟨read,empty,rfl⟩,issued,closed⟩ := record _ _ _ _ _ sent
    obtain ⟨args,hit⟩ := receipt_front valid rfl event wire
    have called := valid.called
    rw [event] at called
    obtain ⟨_,call⟩ := called.visible
    have changed := call.changed
    rw [empty] at changed
    have fixed : ev.taken = ev.written := Option.some.inj changed
    rw [args,hit] at read
    rw [next_block valid rfl (next _),placed,←fixed,hit] at tail
    exact ⟨_,_,read,⟨issued,closed⟩,_,_,_,tail⟩

theorem OuterCalls.allocated_query
    (calls : OuterCalls machine outerOps)
    (ran : Resumes machine 29 post stop (some 78) mem start) :
    ∃ mid m ℓ, SameSession start mid [] ∧ m (.localSlot 92) = handle 808 811 ℓ [] [] ∧
      m (.allocation ℓ) = uninit 809 813 814 ∧
      m (.localSlot 29) = mem (.localSlot 29) ∧ m (.localSlot 56) = mem (.localSlot 56) ∧
      m (.localSlot 76) = mem (.localSlot 76) ∧ Resumes machine 29 post stop (some 80) m mid := by
  have wire : Wired 29 78 mem [] [29,56,76] := ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨mid,m,q,r,_,out,live,sent,⟨read,rfl⟩,changed,issued,closed,_,tail⟩ :=
    ran.record (d := 92) (fn := 1448) (pc := some 80) calls.new (by decide +kernel)
      (fun _ => rfl) wire
  rw [sent,newQuery,freshBox] at read
  split at read <;> try contradiction
  rename_i free
  cases read
  classical
  let a := Nat.find free
  have vacant : m (.allocation a) = .vacant := Nat.find_spec free
  have put : effects m [] [.allocate a (uninit 809 813 814)] =
      some (replace m (.allocation a) (uninit 809 813 814)) := by
    simp only [effects,List.foldlM_cons,HayateRustUllbcEffects.apply,HayateRustUllbcEffects.destination,
      Option.bind_eq_bind,Option.bind_some,vacant]
    rfl
  have same := Option.some.inj (put.symm.trans changed)
  subst out
  let new := replace (replace m (.allocation a) (uninit 809 813 814)) (.localSlot 92)
    (handle 808 811 a [] [])
  exact ⟨_,new,a,⟨issued,closed⟩,root_eq ..,(root_eq m (.allocation a) _),live.slot_eq (by decide),
    live.slot_eq (by decide),live.slot_eq (by decide),tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
