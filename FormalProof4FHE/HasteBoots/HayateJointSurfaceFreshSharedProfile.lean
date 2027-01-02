module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSharedWidths

@[expose] public section
/-! Recover the role parameter block and both geometry words at the width and variable reads. -/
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

def FoldSite.profile (fs : FoldSite) : Fin 4 := if fs.main then 0 else 2
def FoldSite.paramSlot (fs : FoldSite) := if fs.main then 1 else 2
def FoldSite.paramCell (fs : FoldSite) := if fs.main then 102 else 411
def FoldSite.paramRef (fs : FoldSite) :=
  if fs.main then parameterRef 102 else Datum.pointer (stageAddr 411) none

def FoldSite.words (fs : FoldSite) (num width : Nat) : List ProfileWord :=
  [⟨fs.profile,0,num⟩,⟨fs.profile,1,width⟩]

structure FoldProfile (fs : FoldSite) (mem : Heap) (ptr : Addr) (num width : Nat) : Prop where
  arg : mem (.localSlot fs.paramSlot) = fs.paramRef
  cell : mem (.allocation fs.paramCell) = parameterRecord ptr
  outer : OuterRef ptr
  vars : (geometryWord (profileRole ptr fs.profile) 0).load mem = some (.bits num)
  dimension : (geometryWord (profileRole ptr fs.profile) 1).load mem = some (.bits width)

theorem FoldProfile.of_record (arg : mem (.localSlot fs.paramSlot) = fs.paramRef)
    (stored : ParameterSet mem ptr fs.paramCell ids (fs.words num width)) :
    FoldProfile fs mem ptr num width :=
  ⟨arg,stored.cell,stored.roles.1,stored.geometry ⟨fs.profile,0,num⟩ List.mem_cons_self,
    stored.geometry ⟨fs.profile,1,width⟩ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem KeyOrigin.shared_profile (init : KeyOrigin lib entry packet k)
    (stamps : StampOrigin lib entry ids)
    (geom : ProfileWords entry.heap (.root (.allocation 0)) (fs.words num width))
    (seen : Reach lib pick entry fs.parent x mem xs ans y a)
    (prior : Before lib fs.parent j (enter fs.parent mem xs) after)
    (point : j = fs.widthPC ∨ j = fs.vars) :
    ∃ ptr, FoldProfile fs after ptr num width := by
  cases fs with
  | fused =>
    have context := stamps.rotation_fields (v := .batch) geom seen
    have saved := rotation_saved (v := .batch) init.storage init.host prior
      (by rcases point with rfl | rfl <;> decide +kernel)
    obtain ⟨arg,ptr,stored⟩ := context.existing saved
    exact ⟨ptr,.of_record arg stored⟩
  | prefixed =>
    have context := stamps.rotation_fields (v := .general17) geom seen
    have saved := rotation_saved (v := .general17) init.storage init.host prior
      (by rcases point with rfl | rfl <;> decide +kernel)
    obtain ⟨arg,ptr,stored⟩ := context.existing saved
    exact ⟨ptr,.of_record arg stored⟩
  | key =>
    have root := (init.frame (solo := false) seen nofun).1
    have context := stamps.switch_fields (solo := false) geom seen
    obtain ⟨arg,ptr,_,stored⟩ := init.storage.extraction_profile (solo := false)
      (num := num) (width := width) root.transcript context prior
      (by rcases point with rfl | rfl <;> decide +kernel)
    exact ⟨ptr,.of_record arg stored⟩

theorem FoldProfile.kept (data : FoldProfile fs mem ptr num width)
    (save : SavedSlots keep mem after) (includeArg : fs.paramSlot ∈ keep) :
    FoldProfile fs after ptr num width :=
  ⟨(save.slot_eq includeArg).trans data.arg,(save.allocations _).trans data.cell,data.outer,
    (save.load (a₀ := geometryWord (profileRole ptr fs.profile) 0) data.outer).trans data.vars,
    (save.load (a₀ := geometryWord (profileRole ptr fs.profile) 1) data.outer).trans data.dimension⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
