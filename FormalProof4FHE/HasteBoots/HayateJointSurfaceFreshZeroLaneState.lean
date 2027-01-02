module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroLaneRead

@[expose] public section
/-! Maintain the two outer vectors and the unsigned loop counter throughout a round check. -/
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
structure LaneArgs (width : Nat) (evalPtr expPtr : Addr) (evals expected : List Datum)
    (mem : Heap) : Prop where
  size : mem (.localSlot 1) = .bits width
  row : mem (.localSlot 2) = endView evalPtr evals
  claimed : mem (.localSlot 3) = endView expPtr expected
  values : OuterRead evalPtr (.vector evals) mem
  target : OuterRead expPtr (.vector expected) mem

structure LaneState (width : Nat) (evalPtr expPtr : Addr) (evals expected : List Datum)
    (lane : Nat) (mem : Heap) : Prop extends LaneArgs width evalPtr expPtr evals expected mem where
  current : mem (.localSlot 4) = .bits lane

def laneKeep := [1,2,3,4]

theorem LaneArgs.kept
    (args : LaneArgs width evalPtr expPtr evals expected mem) (save : SavedSlots [1,2,3] mem after) :
    LaneArgs width evalPtr expPtr evals expected after :=
  ⟨(save.slot_eq (by decide)).trans args.size,(save.slot_eq (by decide)).trans args.row,
    (save.slot_eq (by decide)).trans args.claimed,args.values.saved save,args.target.saved save⟩

theorem LaneState.kept
    (args : LaneState width evalPtr expPtr evals expected lane mem)
    (save : SavedSlots laneKeep mem after) :
    LaneState width evalPtr expPtr evals expected lane after :=
  ⟨args.toLaneArgs.kept (save.thin (by simp [laneKeep])),(save.slot_eq (by decide)).trans args.current⟩

theorem LaneArgs.initial
    (args : LaneArgs width evalPtr expPtr evals expected mem)
    (ran : Resumes lib 28 post y (some 0) mem x) :
    ∃ m, LaneState width evalPtr expPtr evals expected 0 m ∧ Resumes lib 28 post y (some 1) m x := by
  apply ran.local_step
  intro _ _
  exact ⟨_,rfl,args.kept ⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem LaneState.guard
    (args : LaneState width evalPtr expPtr evals expected lane mem)
    (ran : Resumes lib 28 post y (some 1) mem x)
    (le : lane ≤ width) (fit : width < 2^64) :
    ∃ m, LaneState width evalPtr expPtr evals expected lane m ∧
      Resumes lib 28 post y (some (if lane < width then 2 else 3)) m x := by
  apply ran.local_exit (check := fun m => SavedSlots laneKeep mem m ∧
    m (.localSlot 5) = .bits (Visitor.ltWord lane width)) rfl
  · rw [←overwrite args.current,←overwrite args.size]
    exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩
  rintro m ⟨keep,bit⟩
  simp only [Visitor.ltWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (le.trans_lt fit),
    Nat.mod_eq_of_lt fit] at bit
  suffices ∃ m', runExit lib 28 1 m =
      some (some (if lane < width then 2 else 3),m') ∧ SavedSlots laneKeep m m' by
    obtain ⟨_,hit,save⟩ := this
    exact ⟨_,hit,args.kept (keep.trans save)⟩
  rw [←overwrite bit]
  by_cases lt : lane < width
  · rw [ite_eq_left lt,decide_eq_true lt]
    exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  rw [ite_eq_right lt,decide_eq_false lt]
  exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
