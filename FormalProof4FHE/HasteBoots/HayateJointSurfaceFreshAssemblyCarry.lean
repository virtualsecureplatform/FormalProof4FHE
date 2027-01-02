module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshAssemblyRegions
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshAssemblyCopy

@[expose] public section
/-! Carry the exact value to each consumer, accounting for closure loans and prefix boxes. -/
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
theorem FoldSite.keep_slot (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (seen : Reach lib pick entry fs.parent x mem xs ans y a)
    (clear : fs.clearSlot d) (ok : fs.protectedSlot d j = true)
    (prior : Before lib fs.parent j (enter fs.parent mem xs) m₀)
    (step : Transition lib fs.parent j m₀ m₁) :
    m₁ (.localSlot d) = m₀ (.localSlot d) := by
  cases fs with
  | fused =>
    obtain ⟨left,right⟩ := clear
    exact (guarded_parent (keep := [d]) init.host.foreign init.storage.clean step
      ScheduleSite.fused.columnLoans ok
      (batch_free_loans (by simpa using left) (by simpa using right)
        init.host.foreign prior)).slot_eq List.mem_cons_self
  | prefixed =>
    obtain ⟨receiver,boxes⟩ := clear
    rcases Bool.or_eq_true_iff.mp ok with box | ordinary
    · exact boxes_keep boxes init.host.boxes init.host.foreign
        (List.contains_iff_mem.mp box) prior step
    exact (guarded_parent (keep := [d]) init.host.foreign init.storage.clean step
      ScheduleSite.prefixed.columnLoans ordinary
      (prefix_free_loans (by simpa using receiver) init.host.foreign prior)).slot_eq List.mem_cons_self
  | key =>
    obtain ⟨reserved,left,right⟩ := clear
    obtain ⟨point,safe⟩ := Bool.and_eq_true_iff.mp ok
    apply (init.storage.guarded_step (keep := [d]) (exceptions := batchLoans)
      reserved step safe ?_).slot List.mem_cons_self
    intro borrowed
    have root := (init.frame (solo := false) seen nofun).1
    have live := (Bool.or_eq_true_iff.mp point).resolve_left (by simp [borrowed])
    obtain ⟨_,tx⟩ := (init.storage.key_live root std read prior live).transcript root
    exact batch_loans init.storage prior tx (by simp [left,right]) borrowed

theorem ProductSource.preserves (src₀ : ProductSource lib pick entry fs packet k num width build₀)
    (visit : VisitedFrame lib pick entry fuel depth fs.parent x mem xs post ans y a ps)
    (seen : Occurs ps dst p) (cert : tracedInterval fs.parent src dst pcs = true ∧
      pcs.all (fs.protectedSlot d) = true ∧ fs.clearSlot d)
    (first : inInterval pcs dst 0 = false) :
    ∃ r, Occurs ps src r ∧ r.after (.localSlot d) = p.mem (.localSlot d) := by
  obtain ⟨_,_,_,std,read,_⟩ := src₀.prelude
  apply seen.interval (P := fun m => ∃ r, Occurs ps src r ∧
    r.after (.localSlot d) = m (.localSlot d)) visit.2.2.2 cert.1 visit.2.1.top first
    (fun r old => ⟨r,old,rfl⟩)
  rintro j m t live before step ⟨r,old,h⟩
  have held := FoldSite.keep_slot src₀.init std read visit.1 cert.2.2
    (List.all_eq_true.mp cert.2.1 _ live) before step
  exact ⟨r,old,h.trans held.symm⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
