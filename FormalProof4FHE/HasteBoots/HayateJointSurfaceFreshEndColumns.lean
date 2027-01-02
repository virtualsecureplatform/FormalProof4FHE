module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndVectors

@[expose] public section
/-! Read and reborrow the first two columns and retain the scalar address at the same gate. -/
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
theorem BatchLocals.first_column
    (input : BatchLocals pack₀ proof₀ n mem)
    (layout : BatchLayout pack₀ cfg₀ tablePtr (factorShape num width nf terms) mem)
    (data : OuterRead (extractColumn tablePtr 0 n) (.vector acc) mem)
    (methods : FactorMethods lib checks)
    (first : Transition lib 79 11 mem m₁) (second : Transition lib 79 15 m₁ after) :
    SavedSlots [3,5,6,7,8,9] mem after ∧
    after (.localSlot 27) = .pointer cfg₀ none ∧ after (.localSlot 28) = .bits width ∧
    after (.localSlot 29) = .bits num ∧
    after (.localSlot 31) = endView (extractColumn tablePtr 0 n) acc := by
  obtain ⟨m,e,a⟩ := pure_step (d := 34) (fn := 160) first methods.batchAcc rfl
  obtain ⟨m',e',b⟩ := pure_step (d := 31) (fn := 73) second methods.readAcc rfl
  have live := a.kept (keep := [3,5,6,7,8,9]) rfl (by decide)
  have args := (a.after_locals (keep := [27,28,29]) rfl (by decide)).trans (b.kept rfl (by decide))
  obtain ⟨w,num⟩ := layout.read_shape a.ops input.shape
  have sent := layout.index_ends input.data input.gate a
  exact ⟨live.trans (b.kept rfl (by decide)),
    (args.slot_eq (by decide)).trans (layout.read_cfg a.ops input.cfg),
    (args.slot_eq (by decide)).trans w,(args.slot_eq (by decide)).trans num,
    read_batch_ends b sent (data.saved live)⟩

theorem BatchLocals.next_columns
    (input : BatchLocals pack₀ proof₀ n mem)
    (layout : BatchLayout pack₀ cfg₀ tablePtr sh mem)
    (data : OuterRead (extractColumn tablePtr 1 n) (.vector masks) mem)
    (ends : mem (.localSlot 31) = endView (extractColumn tablePtr 0 n) acc)
    (methods : FactorMethods lib checks)
    (first : Transition lib 79 19 mem m₁) (second : Transition lib 79 24 m₁ m₂)
    (third : Transition lib 79 26 m₂ after) :
    SavedSlots [3,5,9,27,28,29] mem after ∧
    after (.localSlot 30) = endView (extractColumn tablePtr 0 n) acc ∧
    after (.localSlot 37) = endView (extractColumn tablePtr 1 n) masks ∧
    after (.localSlot 45) = .pointer (extractColumn tablePtr 2 n) none := by
  obtain ⟨m,e,a⟩ := pure_step (d := 41) (fn := 160) first methods.batchMask rfl
  obtain ⟨m',e',b⟩ := pure_step (d := 38) (fn := 73) second methods.readMask rfl
  obtain ⟨z,e'',c⟩ := pure_step (d := 45) (fn := 326) third methods.batchBody rfl
  have held := a.kept (keep := [3,5,8,9,27,28,29]) rfl (by decide)
  have keep := held.trans (b.kept rfl (by decide))
  have sent := layout.index_masks input.data input.gate a
  have mask := read_batch_mask b sent (data.saved held)
  have first := a.ops.slice (lo := 0) (dst := 30) (a := 18534) (b := 1371)
    (c := 533) (e := 18454) (k := acc.length) ends rfl rfl
  have second := c.ops.slice (lo := 0) (dst := 37) (a := 54947) (b := 1371)
    (c := 533) (e := 54946) (k := masks.length) mask rfl rfl
  have live := ((a.after_locals (keep := [30]) rfl (by decide)).trans (b.kept rfl (by decide))).trans
    (c.kept rfl (by decide))
  exact ⟨(keep.thin (by simp)).trans (c.kept rfl (by decide)),(live.slot_eq List.mem_cons_self).trans first,
    ((c.after_locals (keep := [37]) rfl (by decide)).slot_eq List.mem_cons_self).trans second,
    (layout.saved keep).index_bodies ((keep.slot_eq (by decide)).trans input.data)
      ((keep.slot_eq List.mem_cons_self).trans input.gate) c⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
