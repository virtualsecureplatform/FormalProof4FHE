module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRelationFrame

@[expose] public section
/-! Transport the two read-only direct arguments across either entry and the Hadamard wrapper. -/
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
def directIndex (b : Bool) := if b then 4 else 3

structure DirectArgs (b : Bool) (id : Nat) (shape proof : Addr) (sh zv : Datum)
    (rows : List Datum) (mem : Heap) : Prop where
  tx : mem (.localSlot 1) = allocated id
  shapeRef : mem (.localSlot 2) = .pointer shape none
  proofRef : mem (.localSlot (directIndex b + 1)) = .pointer proof none
  layout : IsolatedRead id shape sh mem
  data : IsolatedRead id proof (relationCell zv rows) mem

def DirectStart (b : Bool) (sh zv : Datum) (rows : List Datum) (mem : Heap) :=
  ∃ id shape proof, DirectArgs b id shape proof sh zv rows mem

theorem direct_entry
    (layout : shape₀.load mem = some sh)
    (data : proof.load mem = some (relationCell zv rows))
    (apart₁ : base shape₀ ≠ some (.allocation id)) (apart₂ : base proof ≠ some (.allocation id))
    (fixed : value push sh = sh) (stable : value push (relationCell zv rows) = relationCell zv rows)
    (tx : xs[0]? = some (allocated id)) (shape : xs[1]? = some (.pointer shape₀ none))
    (cell : xs[directIndex b]? = some (.pointer proof none))
    (size : xs.length = (sourceBody (directParent b)).arity) :
    DirectStart b sh zv rows (enter (directParent b) mem xs) :=
  ⟨2*id+1,migrate push shape₀,migrate push proof,MachineCode.arg size tx,MachineCode.arg size shape,
    MachineCode.arg size cell,⟨outer_enter layout fixed _ xs,push_diff apart₁⟩,
    ⟨outer_enter data stable _ xs,push_diff apart₂⟩⟩

theorem DirectStart.relation (st : DirectStart false sh zv rows mem) :
    ∃ id shape proof, RelationInput id shape proof sh zv rows mem := by
  obtain ⟨id,s,p,st⟩ := st
  exact ⟨id,s,p,⟨st.tx,st.proofRef,st.data⟩,st.shapeRef,st.layout⟩

theorem DirectStart.hadamard (st : DirectStart true sh zv rows mem)
    (fixed : value push sh = sh) (stable : value push (relationCell zv rows) = relationCell zv rows)
    (call : InnerCall lib 8 0 9 6 mem after x y ev inner) :
    DirectStart false sh zv rows (enter 9 ev.taken ev.request.values) := by
  obtain ⟨id,s,p,st⟩ := st
  obtain ⟨m,sent⟩ := call.prepared
  have a : m (.localSlot 7) = allocated id := by
    refine sent.ops.extract (lo := 3) (len := 1) st.tx rfl ?_
    intro t h
    rw [←overwrite h]
    rfl
  have b : m (.localSlot 8) = .pointer s none := by
    refine sent.ops.extract (lo := 5) (len := 1) st.shapeRef rfl ?_
    intro t h
    rw [←overwrite h]
    rfl
  have c : m (.localSlot 10) = .pointer p none := by
    refine sent.ops.extract (lo := 9) (len := 1) st.proofRef rfl ?_
    intro t h
    rw [←overwrite h]
    rfl
  obtain ⟨_,_,frame⟩ := call.frame
  have kept := sent.saved [] rfl
  exact direct_entry (st.layout.toOuterRead.saved kept).read (st.data.toOuterRead.saved kept).read
    st.layout.separate st.data.separate fixed stable
    ((sent.moved 0 7 rfl).trans (congrArg some a)) ((sent.moved 1 8 rfl).trans (congrArg some b))
    ((sent.moved 3 10 rfl).trans (congrArg some c)) frame.size

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
