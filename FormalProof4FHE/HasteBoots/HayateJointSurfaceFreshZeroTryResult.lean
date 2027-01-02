module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroTry

@[expose] public section
/-! Derive a successful child tag from the enclosing Rust cleanup and error paths. -/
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
theorem Resumes.break_arm
    (ran : Resumes lib i post y (some j) mem x)
    (sig : tryAt i j = some (src,dst)) (next : ∀ m, nextBlock lib i j m = some pc)
    (safe : (source i j).any (fun b =>
      b.body.all (Loop.Wiring.Scratch.operation [src])) = true)
    (bad : tagOrBits (mem (.localSlot src)) ≠ some 0) :
    ∃ m mid flow fields, m (.localSlot dst) = Datum.data flow (some 1) fields ∧
      Resumes lib i post y pc m mid := by
  obtain ⟨_,_,_,run⟩ := ran
  obtain ⟨p,_,_,rfl,rfl,rfl,valid,tail⟩ := passage_head run
  have ops : Locals i p.number p.mem p.middle := ⟨_,valid.hit,valid.localRun⟩
  rw [←(ops.kept safe).slot_eq List.mem_cons_self] at bad
  simp only [tryAt,valid.hit,Option.bind_eq_bind,Option.bind_some] at sig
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
    obtain ⟨flow,fields,slot₀⟩ := try_failed sig bad call
    have leave := valid.leaves
    rw [exit,HayateRustUllbcExit.leave] at leave
    rw [(Prod.mk.inj (Option.some.inj leave)).2] at slot₀
    rw [next_block valid rfl (next _)] at tail
    exact ⟨_,_,flow,fields,slot₀,_,_,_,tail⟩

def breakTarget (lib : Imports S) (i j src bad : Nat) :=
  ∀ (m : Heap) (x : S) (flow : Nat) (fields : List Datum) (fuel depth : Nat),
    ∃ after, singleStep lib i j (replace m (.localSlot src) (.data flow (some 1) fields)) x
      fuel depth = some (some bad,after,x)

theorem Resumes.required
    (ran : Resumes lib i post y (some j) mem x) (ok : passed i post)
    (clean : lib.cleanup = Parents.discard) (top : i < count) (check : MachineCode.checked i = true)
    (sig : tryAt i j = some (src,dst)) (next : ∀ m, nextBlock lib i j m = some (some branchPC₀))
    (safe : (source i j).any (fun b =>
      b.body.all (Loop.Wiring.Scratch.operation [src])) = true)
    (test₁ : breakTarget lib i branchPC₀ dst badPC)
    (code : cleanupCode i pcs = true) (reject : rejectedDest i pcs (nextPC (some badPC)) = true) :
    tagOrBits (mem (.localSlot src)) = some 0 := by
  by_contra bad
  obtain ⟨_,_,_,_,failed,tail⟩ := ran.break_arm sig next safe bad
  obtain ⟨_,_,rest⟩ := tail.local_step (pc := some badPC) (test := fun _ => True) (by
    intro _ _
    rw [←overwrite failed]
    obtain ⟨_,hit⟩ := test₁ _ _ _ _ _ _
    exact ⟨_,hit,trivial⟩)
  exact rest.no_failure clean top ok check code reject

theorem InnerCall.passed_body
    (call : InnerCall lib i j k d mem after x y ev inner)
    (ok : tagOrBits (after (.localSlot d)) = some 0) : passed k inner := by
  obtain ⟨_,_,frame⟩ := call.frame
  have h := HayateRustUllbcBranchReads.present (reply_iff.mp frame.returned).1
  rw [call.stored] at ok
  intro _
  rw [h]
  generalize ev.answer.value = z at ok ⊢
  cases z <;> rw [value] <;> try exact ok
  rename_i _ tag₀ _
  cases tag₀ <;> exact ok

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
