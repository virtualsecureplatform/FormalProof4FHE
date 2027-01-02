module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroRoundStep

@[expose] public section
/-! Recover every packed round and the exact return value from an accepted Rust execution. -/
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
theorem RoundState.loop {idx : Nat} {expected query : List Datum} {mem : Heap} {start : State α T}
    (state : RoundState tr roundPtr width rs idx expected query mem)
    (slices : BindCalls machine putLine) (calls : RoundCalls machine putLine compute updateRound)
    (lanes : LaneCalls machine arith) (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 27 post stop (some 8) mem start) (ok : passed 27 post)
    (le : idx ≤ rs.length) (fit : rs.length < 2^64) (bound : 2*width < 2^64) :
    ∃ ops, SameSession start stop ops ∧
      RoundLog arith putLine compute updateRound width rs idx expected query ops
        (post (.localSlot 0)) := by
  obtain ⟨_,_,s₁,st,pos,len,tail⟩ := state.size_read slices ran
  obtain ⟨_,current,more⟩ := st.guard pos len tail le fit
  by_cases lt : idx < rs.length
  · rw [ite_eq_left lt] at more
    have line := List.getElem?_eq_getElem lt
    obtain ⟨_,_,_,_,_,_,s₂,checks₀,encoded,size,small,update,pair₁,new,next⟩ :=
      current.process line bound (by omega) calls lanes clean more ok
    obtain ⟨ops,s₃,rest⟩ := new.loop slices calls lanes clean next ok lt fit bound
    exact ⟨_,(s₁.join s₂).join s₃,.step line checks₀ encoded size small update pair₁ rest⟩
  rw [ite_eq_right lt] at more
  obtain ⟨ret,rfl⟩ := current.finish clean more
  rw [ret]
  exact ⟨_,s₁,.done (by omega)⟩
termination_by rs.length - idx
decreasing_by omega

theorem RoundCalls.accepted
    (calls : RoundCalls machine putLine compute updateRound)
    (slices : BindCalls machine putLine) (lanes : LaneCalls machine arith)
    (clean : machine.cleanup = Parents.discard)
    (frame : Frame machine fuel depth 27 start mem xs post ans stop) (ok : passed 27 post)
    (args : RoundInput tr roundPtr width rs (MachineCode.enter 27 mem xs))
    (target : MachineCode.enter 27 mem xs (.localSlot 3) = .vector expected)
    (bound : 2*width < 2^64) :
    ∃ ops result₀, SameSession start stop ops ∧ ans.value = value pop result₀ ∧
      RoundLog arith putLine compute updateRound width rs 0 expected [] ops result₀ := by
  obtain ⟨_,_,same,fit,st,tail⟩ := args.initialize target slices calls (Frame.resumes frame)
  obtain ⟨ops,clock,log⟩ := st.loop slices calls lanes clean tail ok (Nat.zero_le _) fit bound
  have stored := HayateRustUllbcBranchReads.present (reply_iff.mp frame.returned).1
  refine ⟨ops,_,same.join clock,?_,log⟩
  rw [stored,HayateRustUllbcRelocate.back]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
