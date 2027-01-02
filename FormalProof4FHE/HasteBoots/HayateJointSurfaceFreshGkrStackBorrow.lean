module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackCopy

@[expose] public section
/-! Keep the submitted packet and the returned scalar matrices live at the per-gate borrow. -/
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
open Loop.Wiring.Prelude (okValue)
variable {build : SwitchBuilders} {reg points : List Datum} {arg result₀ : Datum}
open Parents (Locals)
variable {cols coeffs : List Datum} {m : Heap} {proof : Datum}
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
variable {gateCols matrix : List Datum} {b : Bool} {ver : Entry} {pAddr : Addr}
def FoldSite.gateTable (fs : FoldSite) (api : Surface) (ℓ : Nat) :=
  gateField ((fs.envelope api ℓ).field (.adt fs.proofTy none) (fs.field + 1))

theorem FoldSite.stacked_table (b : Bool) (api : Surface) (stacked : api.kind ≠ .direct16) :
    (foldSite b api.kind).gateTable api = fun ℓ => gateField (decompositionAddr api b ℓ) := by
  cases b <;> cases api <;> first | rfl | contradiction

set_option maxHeartbeats 38000000 in
theorem FoldPacket.at_values (data : FoldPacket fs entry.api packet ℓ (enter fs.parent mem xs))
    (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (seen : Reach lib pick entry fs.parent x mem xs ans y a)
    (before : Before lib fs.parent fs.readValues (enter fs.parent mem xs) after) : FoldPacket fs entry.api packet ℓ after := by
  obtain ⟨cell,ref,out⟩ := data
  have present : enter fs.parent mem xs (.allocation ℓ) ≠ .vacant := by rw [cell];exact init.live
  cases fs with
  | fused =>
    have saved := rotation_saved (v := .batch) init.storage init.host before
      (by decide +kernel)
    exact ⟨(saved.occupied _ present).trans cell,saved.proof.trans ref,out⟩
  | prefixed =>
    have saved := rotation_saved (v := .general17) init.storage init.host before
      (by decide +kernel)
    exact ⟨(saved.occupied _ present).trans cell,saved.proof.trans ref,out⟩
  | key =>
    have root := (init.frame (solo := false) seen nofun).1
    have live := init.storage.key_live root std read before
      (by decide +kernel)
    exact ⟨(live.inputs (.allocation ℓ) (out rfl)).trans cell,
      (live.inputs.slot (by decide)).trans ref,out⟩

theorem ProductSource.lookup_values
    (src₀ : ProductSource lib pick entry fs packet k num width build₀)
    (stored : InHeaderPacket packet (fs.gateTable entry.api) (.vector gateCols))
    (visit : VisitedFrame lib pick entry fuel depth fs.parent x mem xs post ans y a ps)
    (seen : Occurs ps fs.stackLookup p) (event : p.event = some ev)
    (ret : ev.answer.value = okValue 207 (.vector points))
    (used : Occurs ps fs.readValues r) :
    ∃ ℓ, r.mem (.localSlot fs.lookupPoints) = .vector points ∧
      r.mem (.localSlot fs.dataSlot) = .pointer (fs.envelope entry.api ℓ) none ∧
      OuterRead (fs.gateTable entry.api ℓ) (.vector gateCols) r.mem := by
  obtain ⟨_,_,_,std,read,_⟩ := src₀.prelude
  obtain ⟨ℓ,data⟩ := src₀.init.fold_packet (fs := fs) visit.1
  have saved := data.at_values src₀.init std read visit.1 (used.prefix_run visit.2.2.2)
  obtain ⟨_,copy,held⟩ := src₀.preserves visit used fs.lookup_interval (by cases fs <;> rfl)
  refine ⟨ℓ,held.symm.trans (FoldSite.lookup_returned visit seen event ret copy),
    saved.reference,⟨?_,stored _ _ saved.cell⟩⟩
  cases fs <;> cases entry.api <;> intro _ <;> nofun

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
