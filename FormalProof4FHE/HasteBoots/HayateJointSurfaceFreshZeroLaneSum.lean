module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroLaneOffsets

@[expose] public section
/-! Read the operands actually moved into Goldilocks addition and the borrowed sum. -/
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
theorem PureStep.lane_sum
    (call : PureStep 28 7 10 arith.add mem after m ev)
    (a : ev.request.values[0]? = some v) (b : ev.request.values[1]? = some v₁) :
    arith.plus v v₁ = some (after (.localSlot 10)) := by
  rw [call.stored]
  have eval := call.answer
  generalize ev.request.values = inputs at a b eval
  unfold LaneOperations.add at eval
  split at eval <;> try contradiction
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at a b
  rw [←a,←b]
  exact eval

theorem LaneState.sum
    (args : LaneState width evalPtr expPtr evals expected lane mem)
    (pos : mem (.localSlot 17) = .bits (2*lane+1))
    (left : evals[2*lane]? = some (mem (.localSlot 11)))
    (calls : LaneCalls machine arith)
    (ran : Resumes machine 28 post stop (some 7) mem start) :
    ∃ mid m a b, SameSession start mid [] ∧ LaneState width evalPtr expPtr evals expected lane m ∧
      evals[2*lane]? = some a ∧ evals[2*lane+1]? = some b ∧
      arith.plus a b = some (m (.localSlot 10)) ∧ Resumes machine 28 post stop (some 9) m mid := by
  obtain ⟨_,_,_,_,call,same,tail⟩ :=
    ran.pure_call (d := 10) (fn := 323) (pc := some 9) calls.add (by decide +kernel) (fun _ => rfl)
  have right := read_lane_entry (dst := 16) call.ops rfl (by decide +kernel)
    args.row pos args.values.read
  have keep := call.ops.kept (keep := [11]) (by decide +kernel)
  have first := (call.moved 0 11 rfl).trans (congrArg some (keep.slot_eq List.mem_cons_self))
  have sum₀ := call.lane_sum first (call.moved 1 16 rfl)
  exact ⟨_,_,_,_,same,args.kept (call.kept (by decide +kernel) (by decide)),
    left,right,sum₀,tail⟩

theorem LaneState.check_target
    (args : LaneState width evalPtr expPtr evals expected lane mem)
    (ran : Resumes lib 28 post y (some 9) mem x) :
    ∃ m, LaneState width evalPtr expPtr evals expected lane m ∧
      m (.localSlot 9) = localPointer 10 ∧ m (.localSlot 10) = mem (.localSlot 10) ∧
      m (.localSlot 23) = .bits lane ∧ Resumes lib 28 post y (some 11) m x := by
  obtain ⟨m,ops,tail⟩ := ran.bounds (d := 25) (k := 11) ⟨_,_,_,rfl⟩
  have address₀ : m (.localSlot 9) = localPointer 10 :=
    ops.extract (src := 10) (lo := 0) (len := 1) rfl (by decide +kernel)
      (by intro _ _; rfl)
  have pos : m (.localSlot 23) = .bits lane :=
    ops.extract (lo := 5) (len := 1) args.current (by decide +kernel)
      (by intro _ h; rw [←overwrite h]; rfl)
  exact ⟨_,args.kept ((ops.kept (by decide +kernel)).write (d := 25) .vacant (by decide)),
    address₀,(ops.kept (keep := [10]) (by decide +kernel)).slot_eq List.mem_cons_self,pos,tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
