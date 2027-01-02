module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBuildBatchInput

@[expose] public section
/-! Follow successful by-value moves between Rust local slots, including non-copy vectors. -/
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
theorem transferred_local (ops : Locals i j mem after)
    (safe : Parents.apart i j lo 1 src dst = true)
    (code : (source i j).map (fun b => (b.body.drop lo).take 1) =
      some [.assign (.slot dst tag) (.use (.move (.slot src tag)) true)]) :
    after (.localSlot dst) = mem (.localSlot src) := by
  obtain ⟨b,found,steps⟩ := ops
  simp only [Parents.apart,found,Option.any_some,Bool.and_eq_true] at safe
  rw [found,Option.map_some,Option.some.injEq] at code
  obtain ⟨left,before,rest⟩ := splitSteps (n := lo) steps
  obtain ⟨right,at₀,tail⟩ := splitSteps (n := 1) rest
  rw [code] at at₀
  rw [(locals_kept tail safe.2).slot_eq List.mem_cons_self,
    ←(locals_kept before safe.1).slot_eq List.mem_cons_self]
  have live := show ∀ m m' : Heap,
      localSteps [.assign (.slot dst tag) (.use (.move (.slot src tag)) true)] m = some m' →
      m' (.localSlot dst) = m (.localSlot src) from by
    intro m m' step
    have assign : localSteps [.assign (.slot dst tag) (.use (.move (.slot src tag)) true)] m =
        ((m (.localSlot src)).present.bind fun v => some
          (replace (replace m (.localSlot src) .vacant) (.localSlot dst) v)) := by
      simp only [localSteps,MachineCode.step,evaluate,HayateRustUllbcMove.take,
        HayateRustUllbcHeap.operand,HayateRustUllbcHeap.read,HayateRustUllbcHeap.address,
        Addr.load,Option.bind_eq_bind,Option.bind_some]
      cases m (.localSlot src) <;> rfl
    rw [assign] at step
    generalize m (.localSlot src) = v at step ⊢
    cases v <;> first | contradiction | cases step; exact root_eq ..
  exact live _ _ at₀

theorem assembler_moves (ops : Locals 20 347 mem after) :
    after (.localSlot 493) = mem (.localSlot 453) ∧
    after (.localSlot 494) = mem (.localSlot 461) :=
  ⟨transferred_local (lo := 4) (tag := 7803) ops rfl rfl,
    transferred_local (lo := 7) (tag := 7803) ops rfl rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
