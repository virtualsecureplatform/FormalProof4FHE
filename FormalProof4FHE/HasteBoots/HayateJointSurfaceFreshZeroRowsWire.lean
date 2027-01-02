module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroFirstDraw

@[expose] public section
/-! Read the two slices, including the literal zero offset of the mixing matrix. -/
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
theorem mixing_wire
    (view : mem (.localSlot 32) = localView 18 xs)
    (dim : mem (.localSlot 6) = .bits n) :
    Wired 84 35 mem [localView 18 xs,.bits 0,.bits n] [2,6,18] := by
  obtain ⟨last,used,hit,front₀,live⟩ : ∃ m used, runLocals 84 35 mem = some m ∧
      frontAfter 84 35 m = some ([localView 18 xs,.bits 0,.bits n],used) ∧
      SavedSlots [2,6,18] mem used := by
    let m := replace mem (.localSlot 31) (localView 18 xs)
    have run : runLocals 84 35 mem = localSteps [.dead 33,.live 35,
        .assign (.slot 35 533) (.use (.copy (.slot 6 533)) true)] m := by
      change localSteps [Parents.reborrow 32 31 18533 1371 533 19992,_,_,_] mem = _
      rw [localSteps,borrow_run view]
      rfl
    rw [run]
    unfold m
    rw [←overwrite dim]
    exact ⟨_,_,rfl,rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have prep := (front_after hit).trans front₀
  constructor <;> rw [taken,prep]
  · rfl
  exact live

theorem sample_wire
    (view : mem (.localSlot 38) = localView 18 xs)
    (size : mem (.localSlot 2) = .bits width)
    (dim : mem (.localSlot 6) = .bits n) :
    Wired 84 39 mem [localView 18 xs,.bits n,.bits width] [18,30] := by
  obtain ⟨last,used,hit,front₀,live⟩ : ∃ m used, runLocals 84 39 mem = some m ∧
      frontAfter 84 39 m = some ([localView 18 xs,.bits n,.bits width],used) ∧
      SavedSlots [18,30] mem used := by
    let m := replace mem (.localSlot 37) (localView 18 xs)
    have run : runLocals 84 39 mem = localSteps [.dead 39,.live 41,
        .assign (.slot 41 533) (.use (.copy (.slot 6 533)) true),.live 42,
        .assign (.slot 42 533) (.use (.copy (.slot 2 533)) true)] m := by
      change localSteps [Parents.reborrow 38 37 18534 1371 533 18454,_,_,_,_,_] mem = _
      rw [localSteps,borrow_run view]
      rfl
    rw [run]
    unfold m
    rw [←overwrite dim,←overwrite size]
    exact ⟨_,_,rfl,rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have prep := (front_after hit).trans front₀
  constructor <;> rw [taken,prep]
  · rfl
  exact live

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
