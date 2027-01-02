module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRelationInterval

@[expose] public section
/-! Use the exact receipt for packed_zero::verify to bind its query to the direct relation proof. -/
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
def relationField (p : Addr) (d : Nat) := p.field (.adt 78 none) d

theorem RelationBase.zero_cell (st : RelationBase id proof zv rows mem)
    (present : zv.present = some zv) : IsolatedRead id (relationField proof 0) zv mem := by
  refine ⟨⟨st.data.outer,?_⟩,st.data.separate⟩
  rw [relationField,Addr.load,st.data.read]
  exact present

theorem RelationBase.rows_cell (st : RelationBase id proof zv rows mem) :
    OuterRead (relationField proof 1) (.vector rows) mem := by
  refine ⟨st.data.outer,?_⟩
  rw [relationField,Addr.load,st.data.read]
  rfl

theorem RelationReady.wire
    (st : RelationReady id proof sh zv rows mem) :
    Wired 9 64 mem [allocated id,.pointer (.root (.localSlot 24)) none,
      .pointer (relationField proof 0) none] [1,4,24] := by
  rw [←overwrite st.tx,←overwrite st.proofRef]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem RelationReady.zero
    (st : RelationReady id proof sh zv rows mem) (present : sh.present = some sh)
    (read : AcceptedZeros machine sh [zv] reads₀)
    (call : InnerCall machine 9 64 25 108 mem after start stop ev inner)
    (frame : Frame machine fuel depth 25 start ev.taken ev.request.values post ev.answer stop)
    (ok : passed 25 post) :
    ∃ q e eq, RelationReady id proof sh zv rows after ∧
      after (.localSlot 108) = okValue 336 (subclaimCell q e eq) ∧
      reads₀ 0 (issued (written start).closed.length start stop) q e eq := by
  obtain ⟨cell,fixed,stable,verify⟩ := read 0 zv rfl
  obtain ⟨sent,taken₀⟩ := call.wired st.wire
  have live := st.wire.saved
  rw [←taken₀] at live
  have zr := st.toRelationBase.zero_cell cell
  have layout : Addr.load ev.taken (.root (.localSlot 24)) = some sh := by
    rw [Addr.load,live.slot_eq (by decide),st.normalized,present]
  have input : ZeroStart sh zv (enter 25 ev.taken ev.request.values) :=
    ⟨_,_,_,zero_entry (id := id) layout (zr.toOuterRead.saved live).read (by simp [base]) zr.separate fixed stable
      (by rw [sent];rfl) (by rw [sent];rfl) (by rw [sent];rfl) frame.size⟩
  obtain ⟨ops,_,_,_,clock,res,info⟩ := verify _ _ _ _ _ _ _ _ frame ok input
  have held := call.writer (id := id) rfl (by rw [sent];rfl) live (by decide)
  exact ⟨_,_,_,st.preserved held,call.stored.trans res,by rw [clock.emits.read];exact info⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
