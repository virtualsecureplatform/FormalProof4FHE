module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroPackedDegree

@[expose] public section
/-! Follow the variable count, checked degree and proof field through the first packed slice borrow. -/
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
theorem shape_copy {word₀ : Nat}
    (read : HayateRustUllbcHeap.read mem (shapeWord idx) = some (.bits word₀)) :
    step mem (.assign (.slot d 533) (.use (.copy (shapeWord idx)) true)) =
      some (replace mem (.localSlot d) (.bits word₀)) := by
  simp only [MachineCode.step,MachineCode.evaluate,take,operand,read,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem PackedInput.dimensions_wire
    (args : PackedInput id shapePtr claimPtr proof hookPtr
      (factorShape num width nf terms) claims rs mem)
    (degree₀ : mem (.localSlot 6) = .bits d)
    (ops : Locals 26 10 mem after) :
    Wired 26 10 mem [.pointer (packedField proof) none] packedKeep ∧
      taken 26 10 mem (.localSlot 15) = .bits num ∧ taken 26 10 mem (.localSlot 16) = .bits d := by
  obtain ⟨m,keep,front₀,_⟩ :=
    front_suffix (off := 3) (keep := 6 :: packedKeep) ops (by decide +kernel)
  have read := args.shape.variables_read (keep.thin (by simp [packedKeep]))
  have first := front_step (i := 26) (j := 10) (off := 3)
    (by intro b hit; cases hit; rfl) (shape_copy (d := 15) read)
  have h := front₀.trans first
  have out : ∃ used, lastFront 26 10 4 (replace m (.localSlot 15) (.bits num)) =
      some ([.pointer (packedField proof) none],used) ∧ SavedSlots packedKeep m used ∧
      used (.localSlot 15) = .bits num ∧ used (.localSlot 16) = .bits d := by
    rw [←overwrite ((keep.slot_eq (by decide)).trans degree₀),
        ←overwrite ((keep.slot_eq (by decide)).trans args.proofRef)]
    exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl,rfl⟩
  obtain ⟨_,ready,held,size,val⟩ := out
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> rw [taken,h.trans ready]
  · rfl
  · exact (keep.thin (by simp)).trans held
  · exact size
  exact val

theorem PackedInput.view
    (args : PackedInput id shapePtr claimPtr proof hookPtr
      (factorShape num width nf terms) claims rs mem)
    (degree₀ : mem (.localSlot 6) = .bits d) (calls : PackedCalls machine checkRows)
    (ran : Resumes machine 26 post stop (some 10) mem start) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots packedKeep mem m ∧
      m (.localSlot 15) = .bits num ∧ m (.localSlot 16) = .bits d ∧
      m (.localSlot 18) = endView (packedField proof) (roundCells rs) ∧
      Resumes machine 26 post stop (some 13) m mid := by
  obtain ⟨_,ops⟩ := ran.locals
  obtain ⟨wire,size,val⟩ := args.dimensions_wire degree₀ ops
  obtain ⟨_,same,tail⟩ := ran.vector_slice (d := 18) (fn := 178) (pc := some 13)
    calls.initial (by decide +kernel) (fun _ => rfl) wire (args.grid.saved wire.saved).read
  exact ⟨_,_,same,wire.saved.write (d := 18) (endView (packedField proof) (roundCells rs))
    (by decide),size,val,root_eq ..,tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
