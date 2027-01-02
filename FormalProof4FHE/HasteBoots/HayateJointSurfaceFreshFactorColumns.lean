module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFactorVector

@[expose] public section
/-! Read the dimensions, setup and both normalized vector operands in the direct verifier. -/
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
theorem direct_factor_columns
    (methods : FactorMethods lib checks)
    (setup : mem (.localSlot 8) = .pointer cfg₀ none)
    (layout : mem (.localSlot 234) = factorShape num width nf terms)
    (ends : mem (.localSlot 9) = .vector acc)
    (mask : mem (.localSlot 10) = .vector masks)
    (first : Transition lib 19 202 mem m₁)
    (second : Transition lib 19 206 m₁ after) :
    SavedSlots [7,9,10,11,239] mem after ∧
    after (.localSlot 255) = .pointer cfg₀ none ∧
    after (.localSlot 256) = .bits width ∧ after (.localSlot 257) = .bits num ∧
    after (.localSlot 258) = endView (factorRoot 9) acc ∧
    after (.localSlot 263) = endView (factorRoot 10) masks := by
  obtain ⟨m,e,one⟩ := pure_step (d := 259) (fn := 73) first methods.acc rfl
  obtain ⟨m',e',two⟩ := pure_step (d := 263) (fn := 73) second methods.mask rfl
  have live := one.kept (keep := [7,9,10,11,239]) rfl (by decide)
  have saved := live.trans (two.kept rfl (by decide))
  have args := (one.after_locals (keep := [255,256,257]) rfl (by decide)).trans
    (two.kept rfl (by decide))
  have cfg : m (.localSlot 255) = .pointer cfg₀ none := by
    apply one.ops.extract (lo := 7) (len := 1) setup rfl
    intro m eq
    rw [←overwrite eq]
    rfl
  have w : m (.localSlot 256) = .bits width := by
    apply one.ops.extract (lo := 9) (len := 1) layout rfl
    intro m eq
    rw [←overwrite eq]
    rfl
  have n : m (.localSlot 257) = .bits num := by
    apply one.ops.extract (lo := 11) (len := 1) layout rfl
    intro m eq
    rw [←overwrite eq]
    rfl
  have a : m (.localSlot 260) = localPointer 9 :=
    one.ops.set (idx := 16) (len := 2) rfl (fun _ => rfl)
  have b : m' (.localSlot 264) = localPointer 10 :=
    two.ops.set (idx := 6) (len := 2) rfl (fun _ => rfl)
  have loaded := one.view_at (ptr := factorRoot 9)
    ((one.moved 0 260 rfl).trans (congrArg some a))
    (factor_load (((one.saved [9] rfl).slot_eq List.mem_cons_self).trans ends))
  have send := two.ops.slice (lo := 0) (dst := 258) (a := 32362) (b := 1371)
    (c := 533) (e := 32361) (k := acc.length) loaded rfl rfl
  refine ⟨saved,(args.slot_eq (by decide)).trans cfg,(args.slot_eq (by decide)).trans w,
    (args.slot_eq (by decide)).trans n,
    ((two.after_locals (keep := [258]) rfl (by decide)).slot_eq List.mem_cons_self).trans send,?_⟩
  exact two.view_at ((two.moved 0 264 rfl).trans (congrArg some b))
    (factor_load (((two.saved [10] rfl).slot_eq List.mem_cons_self).trans
      ((live.slot_eq (by decide)).trans mask)))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
