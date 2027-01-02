module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSharedValidation

@[expose] public section
/-! Track the submitted proof allocation at validation and product verification, including transcript separation. -/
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

def FoldSite.envelope (fs : FoldSite) (api : Surface) (ℓ : Nat) :=
  if fs.main then Parents.rotation api ℓ else Parents.switching api ℓ

def FoldSite.proofAddr (fs : FoldSite) (api : Surface) (ℓ : Nat) : Addr :=
  (fs.envelope api ℓ).field (.adt fs.proofTy none) fs.field

structure FoldPacket (fs : FoldSite) (api : Surface) (packet : Datum) (ℓ : Nat) (mem : Heap) : Prop where
  cell : mem (.allocation ℓ) = packet
  reference : mem (.localSlot fs.dataSlot) = .pointer (fs.envelope api ℓ) none
  separate : fs.main = false → shield true [] (.allocation ℓ) = true

theorem KeyOrigin.fold_packet (init : KeyOrigin lib entry packet k)
    (seen : Reach lib pick entry fs.parent x mem xs ans y a) :
    ∃ ℓ, FoldPacket fs entry.api packet ℓ (enter fs.parent mem xs) := by
  cases fs with
  | fused =>
    have site := (Parents.front_of_reach init.seed init.host.foreign init.fixed seen).fused rfl
    obtain ⟨ℓ,cell,ref⟩ := site.2.1.proof
    exact ⟨ℓ,cell,ref,nofun⟩
  | prefixed =>
    have site := (Parents.front_of_reach init.seed init.host.foreign init.fixed seen).prefixed rfl
    obtain ⟨ℓ,cell,ref⟩ := site.2.proof
    exact ⟨ℓ,cell,ref,nofun⟩
  | key =>
    obtain ⟨ℓ,out,cell,ref⟩ := (init.frame (solo := false) seen nofun).2
    exact ⟨ℓ,cell,ref,fun _ => out⟩

theorem FoldPacket.retained (data : FoldPacket fs entry.api packet ℓ (enter fs.parent mem xs))
    (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (seen : Reach lib pick entry fs.parent x mem xs ans y a)
    (before : Before lib fs.parent j (enter fs.parent mem xs) after)
    (point : j = fs.checks ∨ j = fs.vars) : FoldPacket fs entry.api packet ℓ after := by
  obtain ⟨cell,ref,out⟩ := data
  have present : enter fs.parent mem xs (.allocation ℓ) ≠ .vacant := by rw [cell];exact init.live
  cases fs with
  | fused =>
    have saved := rotation_saved (v := .batch) init.storage init.host before
      (by rcases point with rfl | rfl <;> decide +kernel)
    exact ⟨(saved.occupied _ present).trans cell,saved.proof.trans ref,out⟩
  | prefixed =>
    have saved := rotation_saved (v := .general17) init.storage init.host before
      (by rcases point with rfl | rfl <;> decide +kernel)
    exact ⟨(saved.occupied _ present).trans cell,saved.proof.trans ref,out⟩
  | key =>
    have root := (init.frame (solo := false) seen nofun).1
    have live := init.storage.key_live root std read before
      (by rcases point with rfl | rfl <;> decide +kernel)
    exact ⟨(live.inputs (.allocation ℓ) (out rfl)).trans cell,
      (live.inputs.slot (by decide)).trans ref,out⟩

theorem FoldSite.packet_outer (fs : FoldSite) (api : Surface) (ℓ : Nat) :
    OuterRef (fs.proofAddr api ℓ) := by
  cases fs <;> cases api <;> intro _ <;> exact nofun

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
