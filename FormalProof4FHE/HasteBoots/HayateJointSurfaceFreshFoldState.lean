module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFoldInstall

@[expose] public section
/-! Track the six borrowed operands, the checked index and the accumulated query rows. -/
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
def foldCell (proofs : List Datum) (keys gates : Datum) :=
  Datum.data 185 none [.vector proofs,keys,gates]

structure FoldParams where
  id : Nat
  pcs : Addr
  shape : Addr
  proof : Addr
  weights : Addr
  num : Nat
  width : Nat
  nf : Nat
  terms : List Datum
  proofs : List Datum
  keys : Datum
  gates : Datum
  rows : List (List Datum)
  count : Nat

variable {gp : FoldParams}

def FoldParams.layout (gp : FoldParams) := factorShape gp.num gp.width gp.nf gp.terms
def FoldParams.data (gp : FoldParams) := foldCell gp.proofs gp.keys gp.gates
def FoldParams.lineCells (gp : FoldParams) := roundCells gp.rows

def foldKeep := [1,2,3,4,5,6,7,10]

structure FoldInput (gp : FoldParams) (mem : Heap) : Prop where
  tx : mem (.localSlot 1) = allocated gp.id
  backend : mem (.localSlot 2) = .pointer gp.pcs none
  shapeRef : mem (.localSlot 3) = .pointer gp.shape none
  proofRef : mem (.localSlot 4) = .pointer gp.proof none
  view : mem (.localSlot 5) = endView gp.weights gp.lineCells
  count : mem (.localSlot 6) = .bits gp.count
  layout : IsolatedRead gp.id gp.shape gp.layout mem
  data : IsolatedRead gp.id gp.proof gp.data mem
  rows : IsolatedRead gp.id gp.weights (.vector gp.lineCells) mem

structure FoldState (gp : FoldParams) (idx : Nat) (query : List Datum) (mem : Heap) : Prop
    extends FoldInput gp mem where
  points : mem (.localSlot 7) = .vector query
  current : mem (.localSlot 10) = .bits idx

theorem FoldInput.preserved (args : FoldInput gp mem)
    (live : Across gp.id [1,2,3,4,5,6] mem after) : FoldInput gp after :=
  ⟨(live.slot_eq (by decide)).trans args.tx,(live.slot_eq (by decide)).trans args.backend,
    (live.slot_eq (by decide)).trans args.shapeRef,(live.slot_eq (by decide)).trans args.proofRef,
    (live.slot_eq (by decide)).trans args.view,(live.slot_eq (by decide)).trans args.count,
    args.layout.preserved live,args.data.preserved live,args.rows.preserved live⟩

theorem Across.of_saved (live : SavedSlots keep mem after) : Across id keep mem after := by
  have same : replace mem (.allocation id) (mem (.allocation id)) = mem := by
    funext d
    by_cases h : d = .allocation id
    · subst d; exact root_eq ..
    exact away h
  exact ⟨mem (.allocation id),by rw [same]; exact live⟩

theorem FoldState.preserved (state : FoldState gp idx query mem)
    (live : Across gp.id foldKeep mem after) : FoldState gp idx query after := by
  have thin : Across gp.id [1,2,3,4,5,6] mem after := by
    obtain ⟨r,held⟩ := live
    exact ⟨r,held.thin (by simp [foldKeep])⟩
  exact ⟨state.toFoldInput.preserved thin,(live.slot_eq (by decide)).trans state.points,
    (live.slot_eq (by decide)).trans state.current⟩

theorem FoldState.kept (state : FoldState gp idx query mem)
    (live : SavedSlots foldKeep mem after) : FoldState gp idx query after :=
  state.preserved (Across.of_saved live)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
