module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroRoundReturn

@[expose] public section
/-! Bind each verified row to the fresh challenges, then use those challenges for both outputs. -/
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
theorem RoundState.recompute
    (state : RoundState tr roundPtr width rs idx expected query mem)
    (line : rs[idx]? = some evals)
    (ref₀ : mem (.localSlot 14) = .pointer (roundEntry roundPtr rs idx) none)
    (coin : mem (.localSlot 38) = .vector sample)
    (calls : RoundCalls machine putLine compute updateRound)
    (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 27 post stop (some 28) mem start) (ok : passed 27 post) :
    ∃ mid m targets pair, SameSession start mid [] ∧ updateRound evals sample = some targets ∧
      compute sample = some (.ok pair) ∧
      RoundState tr roundPtr width rs idx targets (query ++ [matrixPair pair]) m ∧
      Resumes machine 27 post stop (some 61) m mid := by
  obtain ⟨_,_,s₁,live,read,tail⟩ := state.eval_view line ref₀ calls ran
  obtain ⟨_,_,s₂,held,a,b,next⟩ :=
    sample_view ((live.slot_eq (by decide)).trans coin) read calls tail
  have saved := live.trans held
  have now := state.kept (saved.thin (by simp))
  obtain ⟨_,_,_,s₃,kept,update,value₀,more⟩ :=
    now.evaluate line ((saved.slot_eq (by decide)).trans coin) a b calls next
  have current := now.kept (kept.thin (by simp))
  obtain ⟨_,_,s₄,new,c,d,rest⟩ := current.install
    (((saved.trans kept).slot_eq (by decide)).trans coin) value₀ calls clean more
  obtain ⟨_,_,_,pair₁,s₅,live₀,result,step⟩ := calls.pair_at c d rest
  obtain ⟨pair,_,rfl,kept₀,seen,leave⟩ := round_pair_accepted clean ok result step
  have ready := new.kept ((live₀.trans kept₀).thin (by simp))
  obtain ⟨_,_,s₆,cb,point₀,exit₀⟩ := ready.callback seen calls leave
  obtain ⟨_,_,s₇,fin,out⟩ := cb.store point₀ calls exit₀
  exact ⟨_,_,_,pair,(((((s₁.silent s₂).silent s₃).silent s₄).silent s₅).silent s₆).silent s₇,
    update,pair₁,fin,out⟩

theorem RoundState.process
    (state : RoundState tr roundPtr width rs idx expected query mem)
    (line : rs[idx]? = some evals) (fit : 2*width < 2^64) (bound : idx + 1 < 2^64)
    (calls : RoundCalls machine putLine compute updateRound) (lanes : LaneCalls machine arith)
    (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 27 post stop (some 13) mem start) (ok : passed 27 post) :
    ∃ mid m bytes ns targets pair,
      SameSession start mid (.append packedRoundLabel bytes :: Feedback.prime packedChallengeLabel width ns) ∧
      LanesChecked arith width (movedCells evals) (movedCells expected) ∧
      putLine evals = some bytes ∧ ns.length = width ∧ width ≤ 548 ∧
      updateRound evals (primeCells ns) = some targets ∧ compute (primeCells ns) = some (.ok pair) ∧
      RoundState tr roundPtr width rs (idx+1) targets (query ++ [matrixPair pair]) m ∧
      Resumes machine 27 post stop (some 8) m mid := by
  obtain ⟨_,_,s₁,checked₀,st,ptr₀,tail⟩ := state.checked_row line fit calls lanes clean ran ok
  obtain ⟨_,_,_,s₂,encoded,live,next⟩ := st.message line ptr₀ calls tail
  obtain ⟨_,_,_,s₃,len,le,held,coins₀,more⟩ :=
    (st.kept (live.thin (by simp))).challenges calls next
  have keep := live.trans held
  obtain ⟨_,_,_,_,s₄,update,pair₁,new,rest⟩ := (st.kept (keep.thin (by simp))).recompute
    line ((keep.slot_eq (by decide)).trans ptr₀) coins₀ calls clean more ok
  obtain ⟨_,ready,out⟩ := new.advance clean bound rest
  exact ⟨_,_,_,_,_,_,((s₁.join s₂).join s₃).silent s₄,checked₀,encoded,len,le,update,pair₁,ready,out⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
