module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSharedConstants

@[expose] public section
/-! Identify the sampler's four arguments at all three shared-product call sites. -/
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

theorem restore_word (eq : mem (.global idx) = .bits n) :
    replace mem (.global idx) (.bits n) = mem := by
  funext d
  by_cases h : d = .global idx
  · subst d
    exact (root_eq ..).trans eq.symm
  exact away h

def weightArgs (tr : Addr) (k : Nat) (main : Bool) : List Datum :=
  [.pointer tr none,.bits k,.bits 6,.bits main.toNat]

def SendsWeights (fs : FoldSite) (k : Nat) (mem : Heap) :=
  ∃ tr, front fs.parent fs.weight mem =
    some (weightArgs tr k fs.main,taken fs.parent fs.weight mem)

set_option maxHeartbeats 28000000 in
theorem KeyOrigin.sends_weights (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (nums : RotationNumbers lib pick entry k) (word : StartedWord entry 5 6)
    (seen : Reach lib pick entry fs.parent x mem xs ans y a)
    (before : Before lib fs.parent fs.weight (enter fs.parent mem xs) after) :
    SendsWeights fs k after := by
  cases fs with
  | fused =>
    have args := nums .batch _ _ _ _ _ _ _ _ seen before (by decide +kernel)
    have saved := rotation_saved (v := .batch) init.storage init.host before (by decide +kernel)
    have deg := (saved.globals 5).trans
      (reached_constant init.host.foreign init.seed init.fixed word seen (by decide))
    refine ⟨.root (.localSlot 145),?_⟩
    rw [←overwrite (args.gates nofun),←restore_word deg]
    rfl
  | prefixed =>
    have args := nums .general17 _ _ _ _ _ _ _ _ seen before (by decide +kernel)
    have saved := rotation_saved (v := .general17) init.storage init.host before (by decide +kernel)
    have deg := (saved.globals 5).trans
      (reached_constant init.host.foreign init.seed init.fixed word seen (by decide))
    refine ⟨.root (.localSlot 165),?_⟩
    rw [←overwrite (args.gates nofun),←restore_word deg]
    rfl
  | key =>
    have root := (init.frame (solo := false) seen nofun).1
    have live := init.storage.key_live root std read before (by decide +kernel)
    have deg := (live.inputs (.global 5) rfl).trans (init.batch_word word seen)
    obtain ⟨id,tx⟩ := live.transcript root
    refine ⟨.root (.allocation (2*(2*id)+1)),?_⟩
    rw [←overwrite (live.gates rfl),←restore_word deg,←overwrite tx]
    rfl

theorem KeyOrigin.weight_input (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (nums : RotationNumbers lib pick entry k) (word : StartedWord entry 5 6)
    (visit : VisitedFrame lib pick entry fuel depth fs.parent x mem xs post ans y a ps)
    (seen : Occurs ps fs.weight p) (event : p.event = some ev) :
    ∃ tr, WeightInput tr k fs.main (enter 43 ev.taken ev.request.values) := by
  obtain ⟨tr,wire⟩ := init.sends_weights std read nums word visit.1 (seen.prefix_run visit.2.2.2)
  have args := (receipt_front (seen.valid visit.2.2.2) seen.pc event wire).1
  rw [args]
  exact ⟨migrate push tr,rfl,rfl,rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
