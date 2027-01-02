module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroPackedVisit

@[expose] public section
/-! Use the enclosing return to derive loop acceptance and recover the unmodified packed result. -/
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
theorem PackedInput.visited
    (args : PackedInput id shapePtr claimPtr proof hookPtr sh claims rs mem)
    (tx₀ : mem (.localSlot 33) = allocated id) (w : mem (.localSlot 34) = .bits width)
    (line : mem (.localSlot 35) = .vector claims)
    (rows₀ : mem (.localSlot 38) = endView (packedField proof) (roundCells rs))
    (stable : movedCells claims = claims) (fixed : movedCells (roundCells rs) = roundCells rs)
    (slices : BindCalls machine putLine) (calls : RoundCalls machine putLine compute updateRound)
    (lanes : LaneCalls machine arith) (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 26 post stop (some 30) mem start) (ok : passed 26 post)
    (bound : 2*width < 2^64) :
    ∃ ops result₀, SameSession start stop ops ∧ post (.localSlot 0) = value pop result₀ ∧
      RoundLog arith putLine compute updateRound width rs 0 claims [] ops result₀ := by
  obtain ⟨mid,m,ev,_,call,rest⟩ := ran.child_call (k := 27) (d := 0) (pc := some 32)
    (by decide +kernel) (fun _ => rfl)
  obtain ⟨ret,rfl⟩ := rest.returns_value (v := m (.localSlot 0)) rfl rfl
  have pass := call.passed_body (by rw [←ret]; exact ok rfl)
  have wire := args.round_wire tx₀ w line rows₀
  obtain ⟨sent,taken₀⟩ := call.wired wire
  have live := wire.saved
  rw [←taken₀] at live
  obtain ⟨_,_,frame⟩ := call.frame
  obtain ⟨input,claim⟩ := round_arguments (id := id) (width := width) frame.size
    (by rw [sent]; rfl) (by rw [sent]; rfl) (by rw [sent]; rfl) (by rw [sent]; rfl)
    (args.grid.saved live).read stable fixed
  obtain ⟨_,_,same,value₀,log⟩ := calls.accepted slices lanes clean frame pass input claim bound
  exact ⟨_,_,same,(ret.trans call.stored).trans value₀,log⟩

def PackedLog (batch : ShapeOperations) (checkRows : CheckRows) (arith : LaneOperations)
    (putLine : List Datum → Option Bytes) (compute : PairMethod) (updateRound : RoundValues)
    (sh : Datum) (num width : Nat) (claims : List Datum) (rs : List (List Datum))
    (ops : List Token) (v : Datum) :=
  ∃ d entry₀ loop₀ result₀, batch.validate sh = some (some d) ∧
    checkRows num d (roundCells rs) = some true ∧
    BoundClaim batch putLine sh width claims entry₀ unitPass ∧
    RoundLog arith putLine compute updateRound width rs 0 claims [] loop₀ result₀ ∧
    ops = entry₀ ++ loop₀ ∧ v = value pop (value pop result₀)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
