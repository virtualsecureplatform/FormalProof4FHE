module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRelationInputs

@[expose] public section
/-! The reader's actual session slice verifies the direct rows on both the switching and Hadamard paths. -/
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
variable {weightsPtr checksPtr : Addr} {proofs weights : List Datum} {cnt : Nat}
variable {factors₀ : FoldFactors} {reads₀ : ZeroJudgment} {keyData gateData : Datum}
variable {ops₁ : List Token} {lhs rhs : Addr} {walk₀ : List Datum}
    {zv : Datum} {parts₀ : RoleTokens}
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open Erasure (Base)
open Logged (Router)
variable {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T}
    {path : List (Passage (State α T))} {b : Bool}
theorem relation_replay (source : ActionSource table obj setup w device)
    (safe : Storage (monitored table obj setup w device))
    (methods : RelationMethods (monitored table obj setup w device) checks)
    (present : sh.present = some sh)
    (read : AcceptedZeros (monitored table obj setup w device) sh [zv] reads₀)
    (st : DirectStart false sh zv rows (enter 9 mem xs))
    (now : (written start).closed.length = n)
    (trace : Descent.Chain (monitored table obj setup w device) (decode table point)
      input₀ fuel n (directTrack false) start mem xs ans stop ops) :
    DirectResult reads₀ checks sh rows ops ans.value := by
  simp only [directTrack,Descent.Chain] at trace
  obtain ⟨_,_,_,_,p,ev,visit,hit,event,⟨q,seen,link⟩,_,_,_,_,child,rfl⟩ := trace
  have clock := source.inner_time visit seen (by decide +kernel) now
  rw [link] at clock
  obtain ⟨_,_,_,args⟩ := st.relation
  rw [←clock]
  exact args.accepted safe methods present read visit hit event child.2.1 child.2.2.1

def directReply (b : Bool) (query rows : List Datum) :=
  let ret := singleClaim (.vector query) rows
  if b then value pop (okValue 152 (value pop ret)) else value pop (okValue 308 ret)

theorem hadamard_reply
    (ran : Resumes lib 8 post y (some 2) mem x)
    (out : mem (.localSlot 6) = value pop (okValue 308 (singleClaim (.vector query) rows)))
    (frame : Frame lib fuel depth 8 x₁ origin xs post ans y) :
    ans.value = directReply true query rows := by
  obtain ⟨m,eq,tail⟩ := ran.local_step (pc := some 4)
    (test := fun m => m (.localSlot 0) =
      okValue 152 (value pop (singleClaim (.vector query) rows))) (by
      intro _ _
      rw [←overwrite out]
      exact ⟨_,rfl,rfl⟩)
  have ret := (tail.returns_value (v := m (.localSlot 0)) rfl rfl).1
  have stored := HayateRustUllbcBranchReads.present (reply_iff.mp frame.returned).1
  change ans.value = value pop (okValue 152 (value pop (singleClaim (.vector query) rows)))
  rw [←eq,←ret,stored,HayateRustUllbcRelocate.back]

def DirectLog (b : Bool) (reads : ZeroJudgment) (checks : EndChecks) (sh : Datum)
    (rows : List Datum) (ops : List Token) (result : Datum) : Prop :=
  ∃ q e eq, reads 0 ops q e eq ∧
    checks.check (subclaimCell q e eq) sh (.vector rows) = some true ∧
    result = directReply b q rows

theorem direct_replay (source : ActionSource table obj setup w device)
    (safe : Storage (monitored table obj setup w device))
    (methods : RelationMethods (monitored table obj setup w device) checks)
    (present : sh.present = some sh)
    (stable : value push (relationCell zv rows) = relationCell zv rows)
    (read : AcceptedZeros (monitored table obj setup w device) sh [zv] reads₀)
    (st : DirectStart b sh zv rows (enter (directParent b) mem xs))
    (now : (written start).closed.length = n)
    (trace : Descent.Chain (monitored table obj setup w device) (decode table point)
      input₀ fuel n (directTrack b) start mem xs ans stop ops) :
    DirectLog b reads₀ checks sh rows ops ans.value := by
  cases b with
  | false => exact relation_replay source safe methods present read st now trace
  | true =>
    simp only [directTrack,Descent.Chain] at trace
    obtain ⟨_,_,_,_,p,ev,visit,hit,event,⟨q,seen,link⟩,later⟩ := trace
    have run := visit.2.2.2
    have clock := source.inner_time visit seen (by decide +kernel) now
    rw [link] at clock
    have at₀ := hit.entered run visit.2.1.top (by decide +kernel)
    obtain ⟨_,call⟩ := receipt_inner (k := 9) (d := 6) (hit.valid run) hit.pc event
      (by decide +kernel)
    change DirectStart true sh zv rows (enter Focus.hadamard.parent mem xs) at st
    rw [←at₀.1] at st
    have first := st.hadamard (read 0 zv rfl).2.1 stable call
    obtain ⟨r,e,eq,body,checked,result⟩ :=
      relation_replay source safe methods present read first clock later
    have tail := hit.resume_after (pc := some 2) run (fun _ => rfl)
    exact ⟨r,e,eq,body,checked,hadamard_reply tail (call.stored.trans result) visit.2.1⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
