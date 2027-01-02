module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRelationCheck

@[expose] public section
/-! Recover the singleton query and one deferred claim per terminal row, through the final drops. -/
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
def dropTarget (i j : Nat) : Option Nat := do
  let b ← source i j
  let .drop _ _ k _ := b.exit | none
  return k

theorem Resumes.drop_block
    (ran : Resumes lib i post y (some j) mem x) (target : dropTarget i j = some k) :
    ∃ m mid, Transition lib i j mem m ∧ Resumes lib i post y (some k) m mid := by
  obtain ⟨_,_,_,run⟩ := ran
  obtain ⟨p,_,_,rfl,rfl,rfl,valid,tail⟩ := passage_head run
  have exit := valid.leaves
  simp only [dropTarget,valid.hit,Option.bind_eq_bind,Option.bind_some] at target
  cases e : p.raw.exit <;> rw [e] at target <;> try contradiction
  cases target
  rw [e,HayateRustUllbcExit.leave] at exit
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp exit
  rw [←(Prod.mk.inj (Option.some.inj done)).1] at tail
  exact ⟨_,_,⟨p,_,_,valid,rfl,rfl,rfl⟩,_,_,_,tail⟩

theorem relation_return
    (clean : lib.cleanup = Parents.discard)
    (result : mem (.localSlot 139) = singleClaim (.vector query) rows)
    (ran : Resumes lib 9 post y (some 122) mem x) :
    post (.localSlot 0) = okValue 308 (singleClaim (.vector query) rows) := by
  obtain ⟨_,_,set₀,tail⟩ := ran.drop_block (k := 124) rfl
  obtain ⟨_,_,a,next⟩ := tail.drop_block (k := 126) rfl
  obtain ⟨m,_,b,last⟩ := next.drop_block (k := 128) rfl
  have out := (last.returns_value (v := m (.localSlot 0)) rfl rfl).1
  have same := result_saved (pcs := [124,126]) (.cons a (.cons b (.nil _))) clean (by decide +kernel)
  rw [out,same]
  exact return_before_drop set₀ clean (by decide +kernel) (by decide +kernel)
    (by rw [←overwrite result];rfl)

theorem RelationBase.output_claims
    (st : RelationBase id proof zv rows mem)
    (sub : mem (.localSlot 105) = subclaimCell query expected equality)
    (methods : RelationMethods lib checks) (safe : Storage lib)
    (ran : Resumes lib 9 post y (some 114) mem x) :
    post (.localSlot 0) = okValue 308 (singleClaim (.vector query) rows) := by
  obtain ⟨m,_,append₀,tail⟩ := ran.continuation (pc := some 117) (fun _ => rfl)
  obtain ⟨m₁,_,first,more⟩ := tail.continuation (pc := some 120) (fun _ => rfl)
  obtain ⟨m₂,_,step,next⟩ := more.continuation (pc := some 122) (fun _ => rfl)
  have held := (safe.step (keep := [1,4,105]) rfl append₀ (by decide +kernel)).kept
  have arg := (held.slot_eq (d := 4) (by decide)).trans st.proofRef
  have word := (held.slot_eq (d := 105) (by decide)).trans sub
  have fetch : Wired 9 117 m [.pointer (relationField proof 1) none] [] := by
    rw [←overwrite arg,←overwrite word]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have sent := methods.values.deref (d := 142) (fn := 178) first rfl fetch (st.rows_cell.saved held)
  have q : m₁ (.localSlot 140) = .vector query := by
    rw [sent,←overwrite arg,←overwrite word]
    rfl
  have view : m₁ (.localSlot 142) = endView (relationField proof 1) rows := by
    rw [sent,root_eq]
  have rows₁ : OuterRead (relationField proof 1) (.vector rows) m₁ := by
    rw [sent]
    exact (st.rows_cell.saved held).saved (fetch.saved.write _ (by decide))
  obtain ⟨o,reply,obs⟩ := pure_step (d := 139) (fn := 757) step methods.claim rfl
  have keep := obs.ops.kept (keep := [140]) rfl
  have a := (obs.moved 0 140 rfl).trans (congrArg some ((keep.slot_eq (by decide)).trans q))
  have loan := obs.ops.slice (lo := 0) (src := 142) (dst := 141) (a := 28116)
    (b := 11274) (c := 533) (e := 28115) view rfl rfl
  have b := (obs.moved 1 141 rfl).trans (congrArg some loan)
  have data := (rows₁.saved (obs.saved [] rfl)).read
  have ev := obs.answer
  unfold makeSingle at ev
  split at ev <;> try contradiction
  rename_i a₀ b₀ inp
  rw [inp] at a b
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at a b
  rw [a,b,read_vector data] at ev
  exact relation_return safe.clean (obs.stored.trans (Option.some.inj ev).symm) next

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
