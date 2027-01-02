module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDirectRotation

@[expose] public section
/-! Identify each direct builder return with the claims borrowed by its checked stage schedule. -/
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
theorem ProductSource.rotation_registry
    (src₀ : ProductSource lib pick entry .fused packet 1 num width build₀)
    (init : RotationOrigin lib entry (some 8)) (calls : RotationBuildMethods lib builder)
    (visit : VisitedFrame lib pick entry fuel depth 5 x mem xs post ans y a ps)
    (seen : Occurs ps 145 p) (event : p.event = some ev)
    (ret : ev.answer.value = okValue 152 (.tuple rows))
    (used : Occurs ps 276 r) (slot₀ : r.mem (.localSlot 299) = .vector reg) :
    RotationStageArgs builder rows reg := by
  have run := visit.2.2.2
  have cert := rotation_build_path.2.2.2
  have staged₀ : ∃ q, Occurs ps 235 q ∧ q.after (.localSlot 299) = r.mem (.localSlot 299) := by
    apply used.interval (P := fun m => ∃ q, Occurs ps 235 q ∧
      q.after (.localSlot 299) = m (.localSlot 299)) run cert.2.1 visit.2.1.top rfl
      (fun q hit => ⟨q,hit,rfl⟩)
    rintro j m m' use _ step ⟨q,hit,h⟩
    have hold := init.storage.step rfl step (List.all_eq_true.mp cert.2.2 _ use)
    exact ⟨q,hit,h.trans (hold.slot List.mem_cons_self).symm⟩
  obtain ⟨_,hit,held⟩ := staged₀
  obtain ⟨_,first,steps⟩ := hit.segment (pcs := [231,233,234]) (src := 231)
    run cert.1 visit.2.1.top rfl
  obtain ⟨n,pv⟩ := src₀.rotation_claim visit seen event ret first
  exact rotation_stage_args calls n (init.direct_lift calls visit first) pv
    (steps.append (.cons (hit.move run) (.nil _))) (held.trans slot₀)

def directCheckPC (b : Bool) := if b then 276 else 288
def directStageSlot (b : Bool) := if b then 299 else 295

def DirectRegistry (lib : Imports S) (pick : Decode α S) (entry : Input α S) (b : Bool)
    (reg : List Datum) :=
  ∃ fuel depth x mem xs post ans y a ps p,
    VisitedFrame lib pick entry fuel depth (role b .direct16) x mem xs post ans y a ps ∧
    Occurs ps (directCheckPC b) p ∧ p.mem (.localSlot (directStageSlot b)) = .vector reg

def DirectStageArgs (builder : RotationBuilder) (build : SwitchBuilders) (b : Bool)
    (rows reg : List Datum) :=
  if b then RotationStageArgs builder rows reg else SwitchStageArgs build rows reg

theorem ProductSource.direct_registry
    (src₀ : ProductSource lib pick entry (productSite b) packet 1 num width build₀)
    (init : RotationOrigin lib entry (some 8)) (rot : RotationBuildMethods lib builder)
    (key : BuildMethods lib build)
    (visit : VisitedFrame lib pick entry fuel depth (role b .direct16) x mem xs post ans y a ps)
    (seen : Occurs ps (directAt b) p) (event : p.event = some ev)
    (ret : ev.answer.value = okValue (if b then 152 else 308) (.tuple rows))
    (checked : DirectRegistry lib pick entry b reg) : DirectStageArgs builder build b rows reg := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,frame,hit,exactly⟩ := checked
  cases role_path_unique src₀.init visit frame (by cases b <;> decide)
  cases b
  · exact src₀.switch_registry key visit seen event ret hit exactly
  exact src₀.rotation_registry init rot visit seen event ret hit exactly

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
