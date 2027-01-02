module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFoldState
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFoldGuard

@[expose] public section
/-! Recover the loop comparison from the same weight slice and its current index. -/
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
theorem FoldState.length_wire
    (state : FoldState gp idx query mem)
    (ops : Locals 30 5 mem after) :
    Wired 30 5 mem [endView gp.weights gp.lineCells] foldKeep ∧
      taken 30 5 mem (.localSlot 12) = .bits idx := by
  obtain ⟨m,save,eq,_⟩ :=
    front_suffix (off := 2) (keep := foldKeep) ops (by decide +kernel)
  let before := replace (replace (replace m (.localSlot 12) (.bits idx))
    (.localSlot 13) .vacant) (.localSlot 14) .vacant
  have cur := (save.slot_eq (by decide)).trans state.current
  have start : lastFront 30 5 2 m = lastFront 30 5 5 before := by
    unfold before
    rw [←overwrite cur]
    rfl
  have view : before (.localSlot 5) = endView gp.weights gp.lineCells :=
    (save.slot_eq (by decide)).trans state.view
  have first := front_step (i := 30) (j := 5) (off := 5)
    (by intro b hit; cases hit; rfl)
    (borrow_run (dst := 14) (a := 22113) (b := 11274) (c := 533) (e := 22115) view)
  have wire := (eq.trans start).trans first
  refine ⟨⟨?_,?_⟩,?_⟩ <;> rw [taken,wire]
  · rfl
  · exact save.trans ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  rfl

theorem FoldState.size_read
    (state : FoldState gp idx query mem)
    (calls : FoldMethods machine factors₀ checks)
    (ran : Resumes machine 30 post stop (some 5) mem start) :
    ∃ mid m, SameSession start mid [] ∧ FoldState gp idx query m ∧
      m (.localSlot 12) = .bits idx ∧ m (.localSlot 13) = .bits gp.rows.length ∧
      Resumes machine 30 post stop (some 7) m mid := by
  obtain ⟨_,ops⟩ := ran.locals
  obtain ⟨wire,pos⟩ := state.length_wire ops
  obtain ⟨_,_,_,live,read,same,rfl,rest⟩ :=
    ran.read (d := 13) (fn := 488) (pc := some 7) calls.length (by decide +kernel)
      (fun _ => rfl) wire
  simp only [sliceSize,endView,FoldParams.lineCells,roundCells,List.length_map] at read
  split at read <;> try contradiction
  cases read
  exact ⟨_,_,same,state.kept (live.write (d := 13) (.bits gp.rows.length) (by decide)),
    pos,root_eq ..,rest⟩

theorem FoldState.guard
    (args : FoldState gp idx query mem)
    (index₀ : mem (.localSlot 12) = .bits idx) (length₀ : mem (.localSlot 13) = .bits gp.rows.length)
    (ran : Resumes lib 30 post y (some 7) mem x)
    (le : idx ≤ gp.rows.length) (fit : gp.rows.length < 2^64) :
    ∃ m, FoldState gp idx query m ∧
      Resumes lib 30 post y (some (if idx < gp.rows.length then 10 else 11)) m x := by
  apply ran.local_exit (check := fun m => SavedSlots foldKeep mem m ∧
    m (.localSlot 11) = .bits (Visitor.ltWord idx gp.rows.length)) rfl
  · rw [←overwrite index₀,←overwrite length₀]
    exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩
  rintro m ⟨keep,bit⟩
  simp only [Visitor.ltWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (le.trans_lt fit),
    Nat.mod_eq_of_lt fit] at bit
  suffices ∃ m', runExit lib 30 7 m =
      some (some (if idx < gp.rows.length then 10 else 11),m') ∧ SavedSlots foldKeep m m' by
    obtain ⟨_,hit,save⟩ := this
    exact ⟨_,hit,args.kept (keep.trans save)⟩
  rw [←overwrite bit]
  by_cases lt : idx < gp.rows.length
  · rw [ite_eq_left lt,decide_eq_true lt]
    exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  rw [ite_eq_right lt,decide_eq_false lt]
  exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
