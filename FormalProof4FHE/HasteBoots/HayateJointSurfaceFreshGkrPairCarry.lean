module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrPairArguments

@[expose] public section
/-! Preserve the two selected claims across intervening private transcript loans. -/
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
open HayateRustTokens (Token)
open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
open Parents (Existing ambient localPointer)
open Loop.Wiring (front)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
    {ps : List (Passage S)} {p p' e : Passage S} {ev : Receipt}
    {a : Call α} {id tag : Nat} {fs : FoldSite}
    {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {pw : PowerMethods} {main : Bool} {gp : FoldParams}
open Loop (Incoming uniqueFrom)
open NativeRootMessage (Digest)
variable {ids : Fin 4 → Digest} {back : Incoming} {r : Passage S}
    {z : Datum} {result : List Datum} {t₁ t₂ : Heap} {P : Heap → Prop}
variable {ℓ : Nat} {proofs weights : List Datum} {keys gates : Datum}
    {shape : ShapeBuilder} {dims : Dimensions} {test₀ : DigitTest}
    {rs : List (List Datum)} {sh : Datum}
open HayateRustUllbcEffects (base)
variable {nf : Nat} {terms : List Datum} {q : Passage S} {ev₁ ev₂ : Receipt}
variable {build₀ : Nat → Nat → Nat → Option Datum}
variable {b : Bool} {zv : Datum} {m₄ m₅ : Heap}
open Loop.Wiring.Prelude (okValue)
variable {build : SwitchBuilders} {out : Option (List Datum)} {reg : List Datum}
    {x₁ y₁ : S} {ans₁ : Reply} {a₁ : Call α} {ps' : List (Passage S)}
    {xs₁ : List Datum} {fuel₁ depth₁ : Nat} {post₁ : Heap} {sq : Datum}
variable {builder : List Datum → Option (Option (List Datum))}
    {middle : Heap} {e : Receipt}
variable {indices matrix targets : List Datum} {claims : Datum}
theorem ProductSource.rotation_lookup_live
    (src₀ : ProductSource lib pick entry .fused packet 1 num width build₀)
    (visit : VisitedFrame lib pick entry fuel depth 5 x mem xs post ans y a ps)
    (seen : Occurs ps 168 p) (event : p.event = some ev)
    (ret : ev.answer.value = okValue 156 (.tuple rows)) (used : Occurs ps 231 r) :
    r.mem (.localSlot 49) = .bits 8 ∧ r.mem (.localSlot 195) = .tuple rows := by
  have run := visit.2.2.2
  have init := src₀.init
  have nums := src₀.numbers .direct16 _ _ _ _ _ _ _ _ visit.1 (used.prefix_run run)
    (by decide +kernel)
  refine ⟨nums.digits,?_⟩
  apply used.interval (P := fun m => m (.localSlot 195) = .tuple rows) run
    rotation_lookup_path.2.2.1 (by decide) rfl (fun _ => rotation_lookup_copy visit seen event ret)
  intro j m m' use before step old
  have kept := init.storage.guarded_step rfl step
    (List.all_eq_true.mp rotation_lookup_path.2.2.2 _ use)
    (fun hit => direct_loans init.storage before hit (by decide))
  exact (kept.slot List.mem_cons_self).trans old

theorem ProductSource.switch_lookup_live
    (src₀ : ProductSource lib pick entry .key packet 1 num width build₀)
    (visit : VisitedFrame lib pick entry fuel depth 19 x mem xs post ans y a ps)
    (seen : Occurs ps 175 p) (event : p.event = some ev)
    (ret : ev.answer.value = okValue 156 (.tuple rows)) (used : Occurs ps 247 r) :
    r.mem (.localSlot 54) = .bits 13 ∧ r.mem (.localSlot 215) = .tuple rows := by
  have init := src₀.init
  have root := (init.frame (solo := true) visit.1 (fun _ => rfl)).1
  have run := visit.2.2.2
  obtain ⟨_,_,_,std,read,_⟩ := src₀.prelude
  have nums := init.storage.key_live root std read (used.prefix_run run) (by decide +kernel)
  refine ⟨nums.digits,?_⟩
  apply used.interval (P := fun m => m (.localSlot 215) = .tuple rows) run
    switch_lookup_path.2.2.1 (by decide) rfl (fun _ => switch_lookup_copy visit seen event ret)
  intro j m m' use before step old
  obtain ⟨point,code⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp switch_lookup_path.2.2.2 _ use)
  obtain ⟨_,tx⟩ := (init.storage.key_live root std read before point).transcript root
  have kept := init.storage.guarded_step rfl step code (single_loans init.storage before tx)
  exact (kept.slot List.mem_cons_self).trans old

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
