module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroPackedCopy

@[expose] public section
/-! Pass the copied target vector and the same rows into the packed round loop. -/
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
def packedHeld := 33 :: 34 :: 35 :: packedKeep

theorem PackedInput.rows_view
    (args : PackedInput id shapePtr claimPtr proof hookPtr sh claims rs mem)
    (calls : PackedCalls machine checkRows)
    (ran : Resumes machine 26 post stop (some 27) mem start) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots packedHeld mem m ∧
      m (.localSlot 38) = endView (packedField proof) (roundCells rs) ∧
      Resumes machine 26 post stop (some 30) m mid := by
  have wire : Wired 26 27 mem [.pointer (packedField proof) none] packedHeld := by
    rw [←overwrite args.proofRef]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,same,tail⟩ := ran.vector_slice (d := 38) (fn := 178) (pc := some 30)
    calls.proof (by decide +kernel) (fun _ => rfl) wire (args.grid.saved wire.saved).read
  exact ⟨_,_,same,wire.saved.write (d := 38) (endView (packedField proof) (roundCells rs))
    (by decide),root_eq ..,tail⟩

theorem PackedInput.round_wire
    (args : PackedInput id shapePtr claimPtr proof hookPtr sh claims rs mem)
    (tx₀ : mem (.localSlot 33) = allocated id) (w : mem (.localSlot 34) = .bits width)
    (line : mem (.localSlot 35) = .vector claims)
    (rows₀ : mem (.localSlot 38) = endView (packedField proof) (roundCells rs)) :
    Wired 26 30 mem [allocated id,.bits width,.vector claims,endView (packedField proof)
      (roundCells rs),forwardedHook hookPtr] [] := by
  have first : front 26 30 mem = lastFront 26 30 0 mem := rfl
  have step₀ := front_step (i := 26) (j := 30) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 37) (a := 28000) (b := 11274) (c := 533) (e := 27999) rows₀)
  have eq := first.trans step₀
  constructor <;> rw [taken,eq,←overwrite tx₀,←overwrite w,←overwrite line,←overwrite args.hook]
  · rfl
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem round_arguments
    (size : xs.length = (sourceBody 27).arity)
    (tx₀ : xs[0]? = some (allocated id)) (w : xs[1]? = some (.bits width))
    (line : xs[2]? = some (.vector claims)) (slice : xs[3]? = some (endView ptr (roundCells rs)))
    (data : ptr.load mem = some (.vector (roundCells rs)))
    (stable : movedCells claims = claims) (fixed : movedCells (roundCells rs) = roundCells rs) :
    RoundInput (.root (.allocation (2*id+1))) (migrate push ptr) width rs (enter 27 mem xs) ∧
      enter 27 mem xs (.localSlot 3) = .vector claims := by
  have view := view_entry (mem := mem) slice size
  have entry := vector_entry data 27 xs
  rw [fixed] at view entry
  refine ⟨⟨MachineCode.arg size tx₀,MachineCode.arg size w,view,entry⟩,?_⟩
  change enter 27 mem xs (.localSlot (2+1)) = _
  rw [MachineCode.arg size line,value,map_eq]
  exact congrArg Datum.vector stable

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
