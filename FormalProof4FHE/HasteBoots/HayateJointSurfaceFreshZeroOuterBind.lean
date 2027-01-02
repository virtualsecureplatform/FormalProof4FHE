module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroOuterInput

@[expose] public section
/-! Read the actual outer shape binder and propagate the accepted degree to the first check. -/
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
theorem outer_degree
    (result : mem (.localSlot 7) = degreeReply (some d))
    (ran : Resumes lib 29 post y (some 2) mem x) :
    ∃ m, SavedSlots outerKeep mem m ∧ m (.localSlot 5) = .bits d ∧
      Resumes lib 29 post y (some 9) m x := by
  obtain ⟨m₁,⟨left,e⟩,tail⟩ := ran.local_step (pc := some 5)
    (test := fun m => SavedSlots outerKeep mem m ∧
      m (.localSlot 6) = okValue 693 (.bits d)) (by
      intro _ _
      rw [←overwrite result]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  obtain ⟨m₂,⟨middle,f⟩,next⟩ := tail.local_step (pc := some 6)
    (test := fun m => SavedSlots outerKeep m₁ m ∧
      m (.localSlot 6) = okValue 693 (.bits d)) (by
      intro _ _
      rw [←overwrite e]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  obtain ⟨_,⟨right,slot₀⟩,rest⟩ := next.local_step (pc := some 9)
    (test := fun m => SavedSlots outerKeep m₂ m ∧ m (.localSlot 5) = .bits d) (by
      intro _ _
      rw [←overwrite f]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  exact ⟨_,(left.trans middle).trans right,slot₀,rest⟩

theorem OuterInput.bound
    (args : OuterInput id ptr proof (factorShape num width nf terms) first₀ rs mem)
    (fixed : value push (factorShape num width nf terms) = factorShape num width nf terms)
    (pos : 0 < num) (fit : num < 2^64)
    (methods : ShapeCalls machine batch) (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 29 post stop (some 0) mem start) (ok : passed 29 post) :
    ∃ mid m ops d, SameSession start mid ops ∧
      BoundZero batch (factorShape num width nf terms) ops (degreeReply (some d)) ∧
      OuterInput id ptr proof (factorShape num width nf terms) first₀ rs m ∧
      m (.localSlot 5) = .bits d ∧ Resumes machine 29 post stop (some 9) m mid := by
  have wire : Wired 29 0 mem [allocated id,.pointer ptr none] outerKeep := by
    rw [←overwrite args.transcript,←overwrite args.shapeRef]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,_,ev,_,call,rest⟩ := ran.child_call (k := 73) (d := 7) (pc := some 2)
    (by decide +kernel) (fun _ => rfl)
  have pass := call.passed_body (outer_bound clean rest ok)
  obtain ⟨sent,taken₀⟩ := call.wired wire
  have live := wire.saved
  rw [←taken₀] at live
  have receiver : ev.request.values[0]? = some (allocated id) := by rw [sent]; rfl
  obtain ⟨_,_,frame⟩ := call.frame
  have shape₀ := shape_arguments frame.size receiver (by rw [sent]; rfl)
    (args.layout.saved live).read fixed
  obtain ⟨_,same,info⟩ := methods.bound_zero clean frame pass shape₀ pos fit
  have value₀ : ∃ d, ev.answer.value = degreeReply (some d) := by
    obtain ⟨d,_,_,_,_,_,_,_,_,done⟩ := info
    exact ⟨d,done⟩
  obtain ⟨d,ret⟩ := value₀
  have held := call.writer rfl receiver live (by decide)
  obtain ⟨_,keep,deg,out⟩ := outer_degree (call.stored.trans ret) rest
  rw [ret] at info
  exact ⟨_,_,_,d,same,info,(args.across held).kept keep,deg,out⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
