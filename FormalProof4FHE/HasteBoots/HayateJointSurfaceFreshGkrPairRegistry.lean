module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRoleReturn

@[expose] public section
/-! Link each direct wrapper receipt to the lookup argument of the actual deferred registry. -/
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
theorem ProductSource.rotation_lookup_registry
    (src₀ : ProductSource lib pick entry .fused packet 1 num width build₀)
    (calls : RotationBuildMethods lib builder)
    (visit : VisitedFrame lib pick entry fuel depth 5 x mem xs post ans y a ps)
    (seen : Occurs ps 168 p) (event : p.event = some ev)
    (ret : ev.answer.value = okValue 156 (.tuple rows))
    (used : Occurs ps 276 r) (slot₀ : r.mem (.localSlot 299) = .vector reg) :
    LookupStageArgs builder build true rows reg := by
  have run := visit.2.2.2
  have cert := rotation_build_path.2.2.2
  have staged₀ : ∃ q, Occurs ps 235 q ∧ q.after (.localSlot 299) = r.mem (.localSlot 299) := by
    apply used.interval (P := fun m => ∃ q, Occurs ps 235 q ∧
      q.after (.localSlot 299) = m (.localSlot 299)) run cert.2.1 visit.2.1.top rfl
      (fun q hit => ⟨q,hit,rfl⟩)
    rintro j m m' use _ step ⟨q,hit,h⟩
    have hold := src₀.init.storage.step rfl step (List.all_eq_true.mp cert.2.2 _ use)
    exact ⟨q,hit,h.trans (hold.slot List.mem_cons_self).symm⟩
  obtain ⟨_,hit,held⟩ := staged₀
  obtain ⟨_,first,steps⟩ := hit.segment (pcs := [231,233,234]) (src := 231)
    run cert.1 visit.2.1.top rfl
  obtain ⟨n,pv⟩ := src₀.rotation_lookup_live visit seen event ret first
  exact rotation_lookup_args calls n pv
    (steps.append (.cons (hit.move run) (.nil _))) (held.trans slot₀)

theorem ProductSource.switch_lookup_registry
    (src₀ : ProductSource lib pick entry .key packet 1 num width build₀)
    (calls : BuildMethods lib build)
    (visit : VisitedFrame lib pick entry fuel depth 19 x mem xs post ans y a ps)
    (seen : Occurs ps 175 p) (event : p.event = some ev)
    (ret : ev.answer.value = okValue 156 (.tuple rows))
    (used : Occurs ps 288 r) (slot₀ : r.mem (.localSlot 295) = .vector reg) :
    LookupStageArgs builder build false rows reg := by
  have run := visit.2.2.2
  obtain ⟨_,hit,held⟩ := staged (solo := true) src₀.init.storage run used slot₀
  obtain ⟨_,first,steps⟩ := hit.segment (pcs := buildRoute true) (src := 247)
    run (build_incoming true) visit.2.1.top rfl
  obtain ⟨n,pv⟩ := src₀.switch_lookup_live visit seen event ret first
  exact switch_lookup_args calls n pv (steps.append (.cons (hit.move run) (.nil _))) held

theorem ProductSource.lookup_registry
    (src₀ : ProductSource lib pick entry (productSite b) packet 1 num width build₀)
    (rot : RotationBuildMethods lib builder) (key : BuildMethods lib build)
    (receipt : RoleReply lib pick entry b .direct16 (okValue 156 (.tuple rows)))
    (checked : DirectRegistry lib pick entry b reg) :
    LookupStageArgs builder build b rows reg := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,visit,seen,event,ret⟩ := receipt
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,frame,hit,exactly⟩ := checked
  cases role_path_unique src₀.init visit frame (by cases b <;> decide)
  cases b
  · exact src₀.switch_lookup_registry key visit seen event ret hit exactly
  exact src₀.rotation_lookup_registry rot visit seen event ret hit exactly

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
