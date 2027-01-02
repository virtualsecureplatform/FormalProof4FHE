module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDirectSites

@[expose] public section
/-! Recover the profile width used by the direct rotation shape, even across the source-collection loop. -/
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
theorem ProductSource.rotation_width
    (src₀ : ProductSource lib pick entry .fused packet k num width build₀)
    (seen : Reach lib pick entry 5 x mem xs ans y a)
    (prior : Before lib 5 139 (enter 5 mem xs) after) :
    after (.localSlot 39) = .bits width := by
  obtain ⟨_,stamps,geom⟩ := src₀.geometry
  obtain ⟨_,other,_,std,_,methods⟩ := src₀.prelude
  have init := src₀.init
  apply frame_interval (P := fun m => m (.localSlot 39) = .bits width)
    prior direct_paths.2.2.1 (by decide) rfl
  · intro m m' before step
    have context := stamps.rotation_fields (v := .direct16) geom seen
    have saved := rotation_saved (v := .direct16) init.storage init.host before (by decide +kernel)
    obtain ⟨arg,ptr,stored⟩ := context.existing saved
    have data := FoldProfile.of_record (fs := .fused) (num := num) (width := width) arg stored
    have wire : Wired 5 33 m [rolePointer ptr 0] [] := by
      have localRun : ∃ t, Parents.Locals 5 33 m t := by
        obtain ⟨p,_,_,valid,num,rfl,rfl⟩ := step
        rw [←num]
        exact ⟨_,_,valid.hit,valid.localRun⟩
      obtain ⟨_,ops⟩ := localRun
      obtain ⟨m₀,save,eq,_⟩ := front_suffix (off := 7) (keep := [1]) ops
        (by decide +kernel)
      have copy := data.kept save (by decide)
      refine ⟨?_,?_⟩ <;> rw [taken,eq]
      · rw [←overwrite copy.arg,←allocated_value copy.cell]
        rfl
      apply (save.thin (other := []) (by simp)).trans
      rw [←overwrite copy.arg,←allocated_value copy.cell]
      exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
    have got := step.foreign (d := 39) (fn := 77) std rfl rfl wire
    change other 77 _ _ = _ at got
    rw [methods.batchWidth] at got
    have w := (wire.saved.load (a₀ := geometryWord (profileRole ptr 0) 1) data.outer).trans
      data.dimension
    exact Option.some.inj (got.symm.trans w)
  intro pc m m' use _ step old
  have kept := init.storage.step rfl step (List.all_eq_true.mp direct_paths.2.2.2 _ use)
  exact (kept.slot List.mem_cons_self).trans old

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
