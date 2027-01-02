module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroPackedBinder

@[expose] public section
/-! Recover the binder transcript from the accepted child and preserve the caller inputs. -/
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
theorem bound_continue
    (result : mem (.localSlot 25) = unitPass)
    (ran : Resumes lib 26 post y (some 19) mem x) :
    ∃ m, SavedSlots packedKeep mem m ∧ Resumes lib 26 post y (some 24) m x := by
  obtain ⟨m₁,⟨left,e⟩,tail⟩ := ran.local_step (pc := some 21)
    (test := fun m => SavedSlots packedKeep mem m ∧
      m (.localSlot 24) = okValue 362 (.tuple [])) (by
      intro _ _
      rw [←overwrite result]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  obtain ⟨m₂,⟨middle,f⟩,next⟩ := tail.local_step (pc := some 22)
    (test := fun m => SavedSlots packedKeep m₁ m ∧
      m (.localSlot 24) = okValue 362 (.tuple [])) (by
      intro _ _
      rw [←overwrite e]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  obtain ⟨_,right,rest⟩ := next.local_step (pc := some 24)
    (test := SavedSlots packedKeep m₂) (by
      intro _ _
      rw [←overwrite f]
      exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩)
  exact ⟨_,(left.trans middle).trans right,rest⟩

theorem PackedInput.bound
    (args : PackedInput id shapePtr claimPtr proof hookPtr
      (factorShape num width nf terms) claims rs mem)
    (shapeFixed : value push (factorShape num width nf terms) = factorShape num width nf terms)
    (stable : movedCells claims = claims) (fit : width < 2^64)
    (methods : ShapeCalls machine batch) (slices : BindCalls machine putLine)
    (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 26 post stop (some 17) mem start) (ok : passed 26 post) :
    ∃ mid m ops, SameSession start mid ops ∧
      BoundClaim batch putLine (factorShape num width nf terms) width claims ops unitPass ∧
      PackedInput id shapePtr claimPtr proof hookPtr (factorShape num width nf terms) claims rs m ∧
      Resumes machine 26 post stop (some 24) m mid := by
  obtain ⟨_,_,ev,_,call,rest⟩ := ran.child_call (k := 85) (d := 25) (pc := some 19)
    (by decide +kernel) (fun _ => rfl)
  have pass := call.passed_body (packed_bound clean rest ok)
  obtain ⟨sent,taken₀⟩ := call.wired args.bind_wire
  have live := args.bind_wire.saved
  rw [←taken₀] at live
  have receiver : ev.request.values[0]? = some (allocated id) := by rw [sent]; rfl
  obtain ⟨_,_,frame⟩ := call.frame
  have shape₀ := shape_arguments frame.size receiver (by rw [sent]; rfl)
    (args.shape.read.saved live).read shapeFixed
  have input := input_arguments frame.size (by rw [sent]; rfl)
    (args.claim.data.saved live).read args.claim.data.separate stable
  obtain ⟨_,same,info⟩ := slices.bound methods frame pass shape₀ input fit
  have ret : ev.answer.value = unitPass := by
    obtain ⟨_,_,_,_,_,_,done⟩ := info
    exact done
  have held := call.writer rfl receiver live (by decide)
  obtain ⟨_,keep,out⟩ := bound_continue (call.stored.trans ret) rest
  rw [ret] at info
  exact ⟨_,_,_,same,info,(args.across held).kept keep,out⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
