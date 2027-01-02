module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFoldIteration

@[expose] public section
/-! Read every checked product in order and recover the exact operation list from an accepted shared verifier. -/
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
variable {gp : FoldParams}
inductive FoldLog (gp : FoldParams) (factors : FoldFactors) (checks : EndChecks)
    (reads : ZeroJudgment) : Nat → List Datum → List Token → Datum → Prop
  | done {idx : Nat} {query : List Datum} (last : idx = gp.rows.length) :
      FoldLog gp factors checks reads idx query [] (okValue 203 (.vector query))
  | step {idx : Nat} {query row q e eq : List Datum} {ops later : List Token} {answer : Datum}
      (line : gp.rows[idx]? = some row) (read : reads idx ops q e eq)
      (checked₀ : gp.rowOK factors checks idx row q e eq)
      (more : FoldLog gp factors checks reads (idx+1) (query ++ [.vector q]) later answer) :
      FoldLog gp factors checks reads idx query (ops ++ later) answer

theorem FoldState.loop {idx : Nat} {query : List Datum} {mem : Heap} {start : State α T}
    (st : FoldState gp idx query mem)
    (calls : FoldMethods machine factors₀ checks)
    (read : AcceptedZeros machine gp.layout gp.proofs reads₀)
    (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 30 post stop (some 5) mem start) (ok : passed 30 post)
    (le : idx ≤ gp.rows.length) (fit : gp.rows.length < 2^64) :
    ∃ ops, SameSession start stop ops ∧
      FoldLog gp factors₀ checks reads₀ idx query ops (post (.localSlot 0)) := by
  obtain ⟨_,_,s₁,state,pos,len,tail⟩ := st.size_read calls ran
  obtain ⟨_,current,more⟩ := state.guard pos len tail le fit
  by_cases lt : idx < gp.rows.length
  · rw [ite_eq_left lt] at more
    have line := List.getElem?_eq_getElem lt
    obtain ⟨_,_,_,_,_,_,s₂,info,checked₀,new,next⟩ :=
      current.process line (by omega) calls read clean more ok
    obtain ⟨ops,s₃,rest⟩ := new.loop calls read clean next ok lt fit
    exact ⟨_,(s₁.join s₂).join s₃,.step line info checked₀ rest⟩
  rw [ite_eq_right lt] at more
  obtain ⟨ret,rfl⟩ := current.finish more
  rw [ret]
  exact ⟨_,s₁,.done (by omega)⟩
termination_by gp.rows.length - idx
decreasing_by omega

theorem FoldMethods.accepted
    (calls : FoldMethods machine factors₀ checks)
    (read : AcceptedZeros machine gp.layout gp.proofs reads₀)
    (clean : machine.cleanup = Parents.discard)
    (frame : Frame machine fuel depth 30 start mem xs post ans stop) (ok : passed 30 post)
    (args : FoldInput gp (enter 30 mem xs)) :
    ∃ ops result₀, SameSession start stop ops ∧ ans.value = value pop result₀ ∧
      FoldLog gp factors₀ checks reads₀ 0 [] ops result₀ := by
  obtain ⟨_,_,same,fit,st,tail⟩ := args.initialize calls (Frame.resumes frame)
  obtain ⟨ops,clock,log⟩ := st.loop calls read clean tail ok (Nat.zero_le _) fit
  have stored := HayateRustUllbcBranchReads.present (reply_iff.mp frame.returned).1
  refine ⟨ops,_,same.join clock,?_,log⟩
  rw [stored,HayateRustUllbcRelocate.back]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
