module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSharedProfile

@[expose] public section
/-! Execute the width read under the prelude contract and carry it to the product construction. -/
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

theorem FoldProfile.width_read (data : FoldProfile fs mem ptr num width)
    (std : PreludeMethods lib radix other) (methods : ShapeMethods lib shape other)
    (step : Transition lib fs.parent fs.widthPC mem after) :
    after (.localSlot fs.widthSlot) = .bits width := by
  have wire : Wired fs.parent fs.widthPC mem [rolePointer ptr fs.profile] [] := by
    have localRun : ∃ m, Parents.Locals fs.parent fs.widthPC mem m := by
      obtain ⟨p,_,_,valid,num,rfl,rfl⟩ := step
      rw [←num]
      exact ⟨_,_,valid.hit,valid.localRun⟩
    obtain ⟨_,ops⟩ := localRun
    obtain ⟨m,save,eq,_⟩ := front_suffix (off := 3) (keep := [fs.paramSlot]) ops
      (by cases fs <;> decide +kernel)
    have copy := data.kept save List.mem_cons_self
    refine ⟨?_,?_⟩ <;> rw [taken,eq]
    · rw [←overwrite copy.arg,←allocated_value copy.cell]
      cases fs <;> rfl
    apply (save.thin (other := []) (by simp)).trans
    rw [←overwrite copy.arg,←allocated_value copy.cell]
    cases fs <;> exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  have got := step.foreign (d := fs.widthSlot) (fn := 77) std
    (by cases fs <;> rfl) (by cases fs <;> rfl) wire
  change other 77 _ _ = _ at got
  rw [methods.batchWidth] at got
  have w := (wire.saved.load (a₀ := geometryWord (profileRole ptr fs.profile) 1) data.outer).trans
    data.dimension
  exact Option.some.inj (got.symm.trans w)

theorem KeyOrigin.shared_width (init : KeyOrigin lib entry packet k)
    (stamps : StampOrigin lib entry ids)
    (geom : ProfileWords entry.heap (.root (.allocation 0)) (fs.words num width))
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (methods : ShapeMethods lib shape other)
    (seen : Reach lib pick entry fs.parent x mem xs ans y a)
    (prior : Before lib fs.parent fs.vars (enter fs.parent mem xs) after) :
    after (.localSlot fs.widthSlot) = .bits width := by
  apply frame_interval (P := fun m => m (.localSlot fs.widthSlot) = .bits width)
    prior fs.width_path.1 (by cases fs <;> decide) (by cases fs <;> rfl)
  · intro m m' before step
    obtain ⟨_,record⟩ := init.shared_profile stamps geom seen before (.inl rfl)
    exact record.width_read std methods step
  intro pc m m' use before step word
  exact (fs.width_held init std read seen use before step).trans word

def FoldSite.digitCount (fs : FoldSite) := if fs.main then 8 else 13
def FoldSite.arity (fs : FoldSite) := if fs.main then 16 else 13

theorem KeyOrigin.shared_digits (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (nums : RotationNumbers lib pick entry k)
    (seen : Reach lib pick entry fs.parent x mem xs ans y a)
    (prior : Before lib fs.parent fs.vars (enter fs.parent mem xs) after) :
    after (.localSlot fs.digitsSlot) = .bits fs.digitCount := by
  cases fs with
  | fused => exact (nums .batch _ _ _ _ _ _ _ _ seen prior (by decide +kernel)).digits
  | prefixed => exact (nums .general17 _ _ _ _ _ _ _ _ seen prior (by decide +kernel)).digits
  | key =>
    have root := (init.frame (solo := false) seen nofun).1
    exact (init.storage.key_live root std read prior (by decide +kernel)).digits

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
