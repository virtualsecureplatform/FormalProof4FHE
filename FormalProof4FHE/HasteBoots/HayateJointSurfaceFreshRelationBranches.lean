module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRelationZero

@[expose] public section
/-! Pass through map_err, Try::branch and the success arms without changing the data inputs. -/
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
theorem relation_zero_branch
    (result : mem (.localSlot 108) = okValue 336 (subclaimCell query expected equality))
    (ran : Resumes lib 9 post y (some 69) mem x) :
    ∃ m, SavedSlots [1,4,24] mem m ∧ m (.localSlot 105) = subclaimCell query expected equality ∧
      Resumes lib 9 post y (some 87) m x := by
  obtain ⟨m1,⟨keep1,res1⟩,run1⟩ := ran.local_step (pc := some 74)
    (test := fun m => SavedSlots [1,4,24] mem m ∧
      m (.localSlot 107) = okValue 499 (subclaimCell query expected equality)) (by
      intro _ _
      rw [←overwrite result]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  obtain ⟨m2,⟨keep2,res2⟩,run2⟩ := run1.local_step (pc := some 78)
    (test := fun m => SavedSlots [1,4,24] m1 m ∧
      m (.localSlot 106) = okValue 498 (subclaimCell query expected equality)) (by
      intro _ _
      rw [←overwrite res1]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  obtain ⟨m3,⟨keep3,res3⟩,run3⟩ := run2.local_step (pc := some 82)
    (test := fun m => SavedSlots [1,4,24] m2 m ∧
      m (.localSlot 106) = okValue 498 (subclaimCell query expected equality)) (by
      intro _ _
      rw [←overwrite res2]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  obtain ⟨m4,⟨keep4,res4⟩,run4⟩ := run3.local_step (pc := some 87)
    (test := fun m => SavedSlots [1,4,24] m3 m ∧
      m (.localSlot 105) = subclaimCell query expected equality) (by
      intro _ _
      rw [←overwrite res3]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  exact ⟨_,(((keep1.trans keep2).trans keep3).trans keep4),res4,run4⟩

theorem relation_checked
    (result : mem (.localSlot 120) = zeroReply true)
    (ran : Resumes lib 9 post y (some 97) mem x) :
    ∃ m, SavedSlots [1,4,105] mem m ∧
      Resumes lib 9 post y (some 114) m x := by
  obtain ⟨m1,⟨keep1,res1⟩,run1⟩ := ran.local_step (pc := some 103)
    (test := fun m => SavedSlots [1,4,105] mem m ∧
      m (.localSlot 119) = okValue 497 (.tuple [])) (by
      intro _ _
      rw [←overwrite result]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  obtain ⟨m2,⟨keep2,res2⟩,run2⟩ := run1.local_step (pc := some 107)
    (test := fun m => SavedSlots [1,4,105] m1 m ∧
      m (.localSlot 118) = okValue 496 (.tuple [])) (by
      intro _ _
      rw [←overwrite res1]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  obtain ⟨m3,⟨keep3,res3⟩,run3⟩ := run2.local_step (pc := some 111)
    (test := fun m => SavedSlots [1,4,105] m2 m ∧
      m (.localSlot 118) = okValue 496 (.tuple [])) (by
      intro _ _
      rw [←overwrite res2]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  obtain ⟨m4,keep4,run4⟩ := run3.local_step (pc := some 114)
    (test := SavedSlots [1,4,105] m3) (by
      intro _ _
      rw [←overwrite res3]
      exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩)
  exact ⟨_,(((keep1.trans keep2).trans keep3).trans keep4),run4⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
