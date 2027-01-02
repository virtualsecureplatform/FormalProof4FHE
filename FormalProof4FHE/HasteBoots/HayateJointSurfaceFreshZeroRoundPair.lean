module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroRoundUpdate

@[expose] public section
/-! Eliminate challenge-pair failure using the actual map_err, Try and cleanup path. -/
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
theorem round_pair_rejected (clean : lib.cleanup = Parents.discard) (ok : passed 27 post)
    (result : mem (.localSlot 55) = pairResult (.error ()))
    (ran : Resumes lib 27 post y (some 40) mem x) : False := by
  obtain ⟨m,_,tr,tail⟩ := ran.continuation (pc := some 41) (fun _ => rfl)
  obtain ⟨e,seen,err⟩ := map_failure_step (src := 55) (dst := 54) (fromTag := 402) (ty := 979)
    (reason := .tuple []) tr (by decide +kernel) (by rw [←overwrite result]; rfl)
  obtain ⟨_,branch,next⟩ := tail.local_step (pc := some 42)
    (test := fun m => m (.localSlot 53) =
      .data 978 (some 1) [.data 361 (some 1) [e]]) (by
      intro _ _
      rw [←overwrite err]
      cases e <;> first | contradiction | exact ⟨_,rfl,rfl⟩)
  obtain ⟨_,_,rest⟩ := next.local_step (pc := some 44) (test := fun _ => True) (by
    intro _ _
    rw [←overwrite branch]
    exact ⟨_,rfl,trivial⟩)
  exact rest.no_failure (pcs := roundCleanup) clean (by decide) ok rfl
    round_cleanup (by decide +kernel)

theorem round_pair_accepted (clean : lib.cleanup = Parents.discard) (ok : passed 27 post)
    (result : mem (.localSlot 55) = pairResult z)
    (ran : Resumes lib 27 post y (some 40) mem x) :
    ∃ pair m, z = .ok pair ∧ SavedSlots (38 :: roundKeep) mem m ∧
      m (.localSlot 52) = matrixPair pair ∧ Resumes lib 27 post y (some 45) m x := by
  cases z with
  | error u => cases u; exact (round_pair_rejected clean ok result ran).elim
  | ok pair =>
    obtain ⟨m0,⟨held0,read0⟩,tail0⟩ := ran.local_step (pc := some 41)
      (test := fun m => SavedSlots (38 :: roundKeep) mem m ∧ m (.localSlot 54) = okValue 979 (matrixPair pair)) (by
        intro _ _
        rw [←overwrite result]
        exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
    obtain ⟨m1,⟨held1,read1⟩,tail1⟩ := tail0.local_step (pc := some 42)
      (test := fun m => SavedSlots (38 :: roundKeep) m0 m ∧ m (.localSlot 53) = okValue 978 (matrixPair pair)) (by
        intro _ _
        rw [←overwrite read0]
        exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
    obtain ⟨m2,⟨held2,read2⟩,tail2⟩ := tail1.local_step (pc := some 43)
      (test := fun m => SavedSlots (38 :: roundKeep) m1 m ∧ m (.localSlot 53) = okValue 978 (matrixPair pair)) (by
        intro _ _
        rw [←overwrite read1]
        exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
    obtain ⟨m3,⟨held3,read3⟩,tail3⟩ := tail2.local_step (pc := some 45)
      (test := fun m => SavedSlots (38 :: roundKeep) m2 m ∧ m (.localSlot 52) = matrixPair pair) (by
        intro _ _
        rw [←overwrite read2]
        exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
    exact ⟨pair,m3,rfl,((held0.trans held1).trans held2).trans held3,read3,tail3⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
