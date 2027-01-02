module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRelationViews

@[expose] public section
/-! Identify the actual subclaim, shape and borrowed values checked before the relation returns. -/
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
def relationLive := [1,4,24,105]

theorem RelationReady.kept
    (st : RelationReady id proof sh zv rows mem) (held : SavedSlots relationLive mem after) :
    RelationReady id proof sh zv rows after :=
  ⟨st.toRelationBase.saved held (by decide) (by decide),(held.slot_eq (by decide)).trans st.normalized⟩

theorem RelationReady.accepted
    (st : RelationReady id proof sh zv rows mem)
    (present : sh.present = some sh)
    (sub : mem (.localSlot 105) = subclaimCell query expected equality)
    (methods : RelationMethods lib checks) (clean : lib.cleanup = Parents.discard)
    (ran : Resumes lib 9 post y (some 87) mem x) (pass : passed 9 post) :
    checks.check (subclaimCell query expected equality) sh (.vector rows) = some true ∧
    ∃ m state, SavedSlots [1,4,105] mem m ∧ Resumes lib 9 post y (some 114) m state := by
  obtain ⟨m₁,_,first,tail⟩ := ran.continuation (pc := some 92) (fun _ => rfl)
  obtain ⟨m₂,_,step,next⟩ := tail.continuation (pc := some 97) (fun _ => rfl)
  have fetch : Wired 9 87 mem [.pointer (relationField proof 1) none] relationLive := by
    rw [←overwrite st.proofRef]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have sent := methods.rows.deref (d := 125) (fn := 178) first rfl fetch st.rows_cell
  have live : SavedSlots relationLive mem m₁ := by
    rw [sent]
    exact fetch.saved.write _ (by decide)
  have firstArg : m₁ (.localSlot 121) = .pointer (.root (.localSlot 105)) none := by
    rw [sent,←overwrite st.proofRef]
    rfl
  have secondArg : m₁ (.localSlot 122) = .pointer (.root (.localSlot 24)) none := by
    rw [sent,←overwrite st.proofRef]
    rfl
  have view : m₁ (.localSlot 125) = endView (relationField proof 1) rows := by
    rw [sent,root_eq]
  obtain ⟨o,reply,obs⟩ := pure_step (d := 120) (fn := 416) step methods.accept rfl
  have keep := obs.ops.kept (keep := [121,122]) rfl
  have a := (obs.moved 0 121 rfl).trans (congrArg some ((keep.slot_eq (by decide)).trans firstArg))
  have b := (obs.moved 1 122 rfl).trans (congrArg some ((keep.slot_eq (by decide)).trans secondArg))
  have loan := obs.ops.slice (lo := 0) (src := 125) (dst := 124) (a := 28105)
    (b := 11274) (c := 533) (e := 28104) view rfl rfl
  have c := (obs.moved 2 124 rfl).trans (congrArg some loan)
  have held := live.trans (obs.saved relationLive rfl)
  have late := obs.kept (keep := relationLive) rfl (by decide)
  have ev := obs.answer
  rw [←obs.stored] at ev
  unfold EndChecks.verify at ev
  split at ev <;> try contradiction
  rename_i a₀ b₀ c₀ inp
  rw [inp] at a b c
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at a b c
  rw [a,b,c] at ev
  have data := (st.rows_cell.saved held).read
  have shape₀ := (held.slot_eq (d := 24) (by decide)).trans st.normalized
  have sub₀ := (held.slot_eq (d := 105) (by decide)).trans sub
  have valid : (subclaimCell query expected equality).present =
      some (subclaimCell query expected equality) := rfl
  simp only [borrowOne,Addr.load,shape₀,sub₀,present,valid,
    read_vector data,Option.bind_eq_bind,Option.bind_some,pure] at ev
  generalize checked : checks.check (subclaimCell query expected equality) sh (.vector rows) = b
  rw [checked] at ev
  cases b with
  | none => contradiction
  | some ok =>
    have out : m₂ (.localSlot 120) = zeroReply ok := (Option.some.inj ev).symm
    cases relation_check_pass clean next pass out
    obtain ⟨_,same,rest⟩ := relation_checked out next
    have saved := (live.trans late)
    refine ⟨rfl,_,_,SavedSlots.trans ?_ same,rest⟩
    exact ⟨saved.allocations,saved.globals,List.map_inj_left.mpr (fun d h =>
      saved.slot_eq (by simp [relationLive] at h ⊢;omega))⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
