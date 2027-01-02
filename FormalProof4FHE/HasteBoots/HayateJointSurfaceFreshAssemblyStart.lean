module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshAssemblyCarry

@[expose] public section
/-! Recover the assembled proof, returned points, gate count and digit count in one frame. -/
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
def FoldSite.gateSlot (fs : FoldSite) := if fs.main then 11 else 8

structure AssemblyStart (fs : FoldSite) (api : Surface) (ℓ k : Nat)
    (points : List Datum) (proof : Datum) (mem : Heap) : Prop where
  count : mem (.localSlot fs.gateSlot) = .bits k
  digits : mem (.localSlot fs.digitsSlot) = .bits fs.digitCount
  pointsAt : mem (.localSlot fs.pointsSlot) = .vector points
  ref : mem (.localSlot fs.proofSlot) = .pointer (fs.proofAddr api ℓ) none
  cell : (fs.proofAddr api ℓ).load mem = some proof

set_option maxHeartbeats 42000000 in
theorem FoldPacket.assembly (data : FoldPacket fs entry.api packet ℓ (enter fs.parent mem xs))
    (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (nums : RotationNumbers lib pick entry k)
    (seen : Reach lib pick entry fs.parent x mem xs ans y a)
    (before : Before lib fs.parent fs.readCoeffs (enter fs.parent mem xs) after) :
    after (.allocation ℓ) = packet ∧ after (.localSlot fs.gateSlot) = .bits k ∧
      after (.localSlot fs.digitsSlot) = .bits fs.digitCount := by
  have present : enter fs.parent mem xs (.allocation ℓ) ≠ .vacant := by rw [data.cell];exact init.live
  cases fs with
  | fused =>
    have saved := rotation_saved (v := .batch) init.storage init.host before (by decide +kernel)
    have words := nums .batch _ _ _ _ _ _ _ _ seen before (by decide +kernel)
    exact ⟨(saved.occupied _ present).trans data.cell,words.gates nofun,words.digits⟩
  | prefixed =>
    have saved := rotation_saved (v := .general17) init.storage init.host before (by decide +kernel)
    have words := nums .general17 _ _ _ _ _ _ _ _ seen before (by decide +kernel)
    exact ⟨(saved.occupied _ present).trans data.cell,words.gates nofun,words.digits⟩
  | key =>
    have root := (init.frame (solo := false) seen nofun).1
    have live := init.storage.key_live root std read before (by decide +kernel)
    exact ⟨(live.inputs (.allocation ℓ) (data.separate rfl)).trans data.cell,
      live.gates rfl,live.digits⟩

theorem ProductSource.assembly_start
    (src₀ : ProductSource lib pick entry fs packet k num width build₀)
    (stored : InHeaderPacket packet (fs.proofAddr entry.api) (foldCell proofs keys gates))
    (visit : VisitedFrame lib pick entry fuel depth fs.parent x mem xs post ans y a ps)
    (seen : Occurs ps fs.product p) (event : p.event = some ev)
    (ret : ev.answer.value = okValue 203 (.vector points)) (use : Occurs ps fs.readCoeffs q) :
    ∃ ℓ, AssemblyStart fs entry.api ℓ k points (foldCell proofs keys gates) q.mem := by
  obtain ⟨_,_,_,std,read,_⟩ := src₀.prelude
  obtain ⟨w,copy,held⟩ := src₀.preserves visit use fs.points_region (by cases fs <;> rfl)
  obtain ⟨r,checks,ref⟩ := src₀.preserves visit use fs.proof_region (by cases fs <;> rfl)
  obtain ⟨ℓ,data⟩ := src₀.init.fold_packet (fs := fs) visit.1
  have run := visit.2.2.2
  have previous := data.retained src₀.init std read visit.1 (checks.prefix_run run) (.inl rfl)
  have wire := previous.check_count stored src₀.calls.checks (checks.move run)
  obtain ⟨cell,count,digits⟩ := data.assembly src₀.init std read src₀.numbers visit.1
    (use.prefix_run run)
  exact ⟨_,count,digits,held.symm.trans (FoldSite.product_returned visit seen event ret copy),
    ref.symm.trans wire.2.2,stored _ _ cell⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
