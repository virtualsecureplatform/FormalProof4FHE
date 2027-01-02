module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndCallback

@[expose] public section
/-! Relocate the exact shape and zero proof separately from the receiver that can be updated. -/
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
structure IsolatedRead (id : Nat) (ptr : Addr) (v : Datum) (mem : Heap) : Prop extends
    OuterRead ptr v mem where
  separate : base ptr ≠ some (.allocation id)

structure ZeroArgs (id : Nat) (shape proof : Addr) (sh z : Datum) (mem : Heap) : Prop where
  transcript : mem (.localSlot 1) = allocated id
  shapeRef : mem (.localSlot 2) = .pointer shape none
  proofRef : mem (.localSlot 3) = .pointer proof none
  layout : IsolatedRead id shape sh mem
  data : IsolatedRead id proof z mem

def ZeroStart (sh z : Datum) (mem : Heap) :=
  ∃ id shape proof, ZeroArgs id shape proof sh z mem

theorem push_diff (apart₀ : base ptr ≠ some (.allocation id)) :
    base (migrate push ptr) ≠ some (.allocation (2*id + 1)) := by
  induction ptr with
  | root r =>
    cases r with
    | localSlot d =>
      change some (Root.allocation (2*d)) ≠ some (.allocation (2*id + 1))
      simp only [ne_eq,Option.some.injEq,Root.allocation.injEq]
      omega
    | global d => nofun
    | allocation d =>
      have sep : OuterRef (.root (.allocation d)) := fun _ => nofun
      exact push_separate sep apart₀
  | staticText => nofun
  | field _ _ _ ih | element _ _ ih | metadata _ ih | slice _ _ ih => exact ih apart₀

theorem zero_entry
    (shape : shapePtr.load mem = some sh)
    (proof : proof₀.load mem = some v)
    (apart₁ : base shapePtr ≠ some (.allocation id)) (apart₂ : base proof₀ ≠ some (.allocation id))
    (fixed : value push sh = sh) (stable : value push v = v)
    (tx : xs[0]? = some (allocated id)) (layout : xs[1]? = some (.pointer shapePtr none))
    (cell : xs[2]? = some (.pointer proof₀ none)) (size : xs.length = (sourceBody k).arity) :
    ZeroArgs (2*id+1) (migrate push shapePtr) (migrate push proof₀) sh v (enter k mem xs) :=
  ⟨MachineCode.arg size tx,MachineCode.arg size layout,MachineCode.arg size cell,
    ⟨outer_enter shape fixed k xs,push_diff apart₁⟩,⟨outer_enter proof stable k xs,push_diff apart₂⟩⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
