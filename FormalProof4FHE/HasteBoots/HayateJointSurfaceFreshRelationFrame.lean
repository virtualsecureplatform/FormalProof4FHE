module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRelationClaims

@[expose] public section
/-! Replay the accepted direct verifier on the exact zero proof, checking and exporting its deferred rows. -/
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
theorem Occurs.resume_after
    (hit : Occurs ps j p)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y (some 0) origin x ps)
    (next : ∀ m, nextBlock lib i j m = some pc) :
    Resumes lib i post y pc p.after p.stop := by
  obtain ⟨pre,rest,at₀⟩ := List.append_of_mem hit.member
  obtain ⟨valid,tail⟩ := Loop.at_tail run at₀
  rw [next_block valid hit.pc (next _)] at tail
  exact ⟨_,_,_,tail⟩

def DirectResult (reads : ZeroJudgment) (checks : EndChecks) (sh : Datum)
    (rows : List Datum) (ops : List Token) (result : Datum) : Prop :=
  ∃ q e eq, reads 0 ops q e eq ∧
    checks.check (subclaimCell q e eq) sh (.vector rows) = some true ∧
    result = value pop (okValue 308 (singleClaim (.vector q) rows))

theorem RelationInput.accepted
    (st : RelationInput id shape₀ proof sh zv rows (enter 9 mem xs))
    (safe : Storage machine) (methods : RelationMethods machine checks)
    (present : sh.present = some sh) (read : AcceptedZeros machine sh [zv] reads₀)
    (visit : VisitedFrame machine point input₀ fuel depth 9 start mem xs post ans stop a path)
    (hit : Occurs path 64 q₀) (event : q₀.event = some ev)
    (child : Frame machine gas stack 25 q₀.start ev.taken ev.request.values inner ev.answer q₀.stop)
    (good : passed 25 inner) :
    DirectResult reads₀ checks sh rows
      (issued (written q₀.start).closed.length q₀.start q₀.stop) ans.value := by
  obtain ⟨_,frame,pass,run⟩ := visit
  have ready := st.ready safe methods.shape (hit.prefix_run run)
  obtain ⟨_,call⟩ := receipt_inner (k := 25) (d := 108) (hit.valid run) hit.pc event
    (by decide +kernel)
  obtain ⟨q,e,eq,state,out,info⟩ := ready.zero present read call child good
  have tail := hit.resume_after (pc := some 69) run (fun _ => rfl)
  obtain ⟨_,held,sub,next⟩ := relation_zero_branch out tail
  have live : RelationReady id proof sh zv rows _ :=
    ⟨state.toRelationBase.saved held (by decide) (by decide),
      (held.slot_eq (by decide)).trans state.normalized⟩
  obtain ⟨valid,_,_,held₁,more⟩ := live.accepted present sub methods safe.clean next pass
  have before := live.toRelationBase.saved held₁ (by decide) (by decide)
  have result := before.output_claims ((held₁.slot_eq (by decide)).trans sub) methods safe more
  have stored := HayateRustUllbcBranchReads.present (reply_iff.mp frame.returned).1
  refine ⟨q,e,eq,info,valid,?_⟩
  rw [←result,stored,HayateRustUllbcRelocate.back]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
