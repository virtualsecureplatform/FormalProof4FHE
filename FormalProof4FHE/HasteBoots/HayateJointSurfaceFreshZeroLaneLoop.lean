module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroLaneAdvance

@[expose] public section
/-! Recover a field consistency check for every accepted lane and prove the loop emits no tokens. -/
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
theorem LaneState.checked_lane
    (args : LaneState width evalPtr expPtr evals expected lane mem)
    (calls : LaneCalls machine arith)
    (ran : Resumes machine 28 post stop (some 2) mem start)
    (ok : passed 28 post) (fit : 2*lane+1 < 2^64) :
    LaneChecked arith evals expected lane ∧
      ∃ mid m, SameSession start mid [] ∧ LaneState width evalPtr expPtr evals expected (lane+1) m ∧
        Resumes machine 28 post stop (some 1) m mid := by
  obtain ⟨_,arg₁,pos,tail⟩ := args.offset ran (by omega)
  obtain ⟨_,arg₂,offset₀,first,next⟩ := arg₁.left pos tail fit
  obtain ⟨_,_,a,b,same,now,left,right,sum₀,more⟩ := arg₂.sum offset₀ first calls next
  obtain ⟨_,input,ptr₀,val,idx₀,rest⟩ := now.check_target more
  obtain ⟨_,_,c,_,clock,current,get,matched,bit,done⟩ := input.compare idx₀ ptr₀ calls rest
  obtain ⟨rfl,_,advanced,out⟩ := current.advance bit done ok (by omega)
  rw [val] at matched
  exact ⟨⟨a,b,c,_,left,right,get,sum₀,matched⟩,_,_,same.silent clock,advanced,out⟩

theorem LaneState.loop {lane : Nat} {mem : Heap} {start : State α T}
    (args : LaneState width evalPtr expPtr evals expected lane mem)
    (calls : LaneCalls machine arith)
    (ran : Resumes machine 28 post stop (some 1) mem start)
    (ok : passed 28 post) (le : lane ≤ width) (fit : 2*width < 2^64) :
    SameSession start stop [] ∧ post (.localSlot 0) = okValue 339 (.tuple []) ∧
      ∀ n, lane ≤ n → n < width → LaneChecked arith evals expected n := by
  obtain ⟨_,input,rest⟩ := args.guard ran le (by omega)
  by_cases less : lane < width
  · rw [ite_eq_left less] at rest
    obtain ⟨check,_,_,clock,now,more⟩ := input.checked_lane calls rest ok (by omega)
    obtain ⟨same,result,tail⟩ := now.loop calls more ok less fit
    refine ⟨clock.silent same,result,?_⟩
    intro n lo hi
    by_cases eq : n = lane
    · exact eq.symm ▸ check
    exact tail n (by omega) hi
  rw [ite_eq_right less] at rest
  obtain ⟨out,rfl⟩ := rest.returns_value (v := okValue 339 (.tuple [])) rfl rfl
  exact ⟨SameSession.idle _,out,by intro n lo hi; omega⟩
termination_by width - lane
decreasing_by omega

theorem LaneCalls.accepted
    (calls : LaneCalls machine arith)
    (frame : Frame machine fuel depth 28 start mem xs post ans stop) (ok : passed 28 post)
    (args : LaneArgs width evalPtr expPtr evals expected (enter 28 mem xs))
    (fit : 2*width < 2^64) :
    SameSession start stop [] ∧ ans.value = okValue 339 (.tuple []) ∧
      LanesChecked arith width evals expected := by
  obtain ⟨_,initial,tail⟩ := args.initial (Frame.resumes frame)
  obtain ⟨same,result,all⟩ := initial.loop calls tail ok (Nat.zero_le _) fit
  have stored := HayateRustUllbcBranchReads.present (reply_iff.mp frame.returned).1
  refine ⟨same,?_,fun n h => all n (Nat.zero_le _) h⟩
  rw [←HayateRustUllbcRelocate.back ans.value,←stored,result]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
