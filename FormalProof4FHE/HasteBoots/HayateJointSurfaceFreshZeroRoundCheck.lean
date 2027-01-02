module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroRoundFrame

@[expose] public section
/-! Require all indexed consistency checks from the actual child frame at the current round. -/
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
def roundCleanup := [25,27,29,32,35,65,47,50,53,57,60,62]

theorem round_cleanup : cleanupCode 27 roundCleanup = true := by decide +kernel

theorem round_checked
    (clean : lib.cleanup = Parents.discard)
    (ran : Resumes lib 27 post y (some 18) mem x) (ok : passed 27 post) :
    tagOrBits (mem (.localSlot 19)) = some 0 := by
  exact ran.required (dst := 18) (branchPC₀ := 19) (badPC := 21) ok clean (by decide) rfl
    (by decide +kernel) (fun _ => rfl) (by decide +kernel)
    (fun _ _ _ _ _ _ => ⟨_,rfl⟩) round_cleanup (by decide +kernel)

theorem check_round_wire
    (size : mem (.localSlot 20) = .bits width)
    (a : mem (.localSlot 21) = endView evalPtr evals)
    (b : mem (.localSlot 25) = localView 3 expected) :
    Wired 27 17 mem [.bits width,endView evalPtr evals,localView 3 expected] (14 :: roundKeep) := by
  have first : front 27 17 mem = lastFront 27 17 0 mem := rfl
  have step₀ := front_step (i := 27) (j := 17) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 24) (a := 18522) (b := 1371) (c := 533) (e := 18504) b)
  have eq := first.trans step₀
  constructor <;> rw [taken,eq,←overwrite size,←overwrite a]
  · rfl
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem RoundState.verify_lanes
    (state : RoundState tr roundPtr width rs idx expected query mem)
    (line : rs[idx]? = some evals) (fit : 2*width < 2^64)
    (size : mem (.localSlot 20) = .bits width)
    (a : mem (.localSlot 21) = endView (roundEntry roundPtr rs idx) evals)
    (b : mem (.localSlot 25) = localView 3 expected)
    (calls : LaneCalls machine arith) (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 27 post stop (some 17) mem start) (ok : passed 27 post) :
    ∃ mid m, SameSession start mid [] ∧ LanesChecked arith width (movedCells evals)
      (movedCells expected) ∧ SavedSlots (14 :: roundKeep) mem m ∧ m (.localSlot 19) = unitPass ∧
      Resumes machine 27 post stop (some 18) m mid := by
  obtain ⟨_,_,ev,_,call,rest⟩ := ran.child_call (k := 28) (d := 19) (pc := some 18)
    (by decide +kernel) (fun _ => rfl)
  have pass := call.passed_body (round_checked clean rest ok)
  have wire := check_round_wire size a b
  obtain ⟨sent,taken₀⟩ := call.wired wire
  have live := wire.saved
  rw [←taken₀] at live
  obtain ⟨_,_,frame⟩ := call.frame
  have claim : (Addr.root (.localSlot 3)).load ev.taken = some (.vector expected) := by
    rw [Addr.load,(live.slot_eq (by decide)).trans state.target]; rfl
  have data := ((state.row_at line).saved live).read
  have args := lane_arguments (width := width) data claim frame.size
    (by rw [sent]; rfl) (by rw [sent]; rfl) (by rw [sent]; rfl)
  obtain ⟨same,result,checks₀⟩ := calls.accepted frame pass args fit
  exact ⟨_,_,same,checks₀,call.untouched rfl live (by decide),call.stored.trans result,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
