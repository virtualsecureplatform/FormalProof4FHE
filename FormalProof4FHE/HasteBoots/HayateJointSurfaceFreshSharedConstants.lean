module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSharedVisit

@[expose] public section
/-! Carry the degree constant through the rotation tail and both calls into batch switching. -/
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

def StartedWord (entry : Input α S) (idx n : Nat) :=
  Port.entered entry.api entry.gates entry.heap (.global idx) = .bits n

set_option maxHeartbeats 36000000 in
theorem KeyOrigin.relay_word (init : KeyOrigin lib entry packet k)
    (word : StartedWord entry idx n)
    (seen : Reach lib pick entry 18 x mem xs ans y a) :
    enter 18 mem xs (.global idx) = .bits n := by
  obtain ⟨i,j,_,_,_,_,_,_,parent,batch,_,call⟩ :=
    parent_frame seen (by cases entry.api <;> decide)
  have got := reached_constant init.host.foreign init.seed init.fixed word parent
  simp only [Parents.allowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at batch
  obtain ⟨_,prior,sent⟩ := call
  rcases batch with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨_,earlier,walk⟩ := prior.segment (srcPC := 369) (pcs := Parents.batchTail)
      Parents.batch_closed.2 (by decide) rfl
    have saved := Parents.batch_preserved init.host.foreign init.host.drops earlier
    have kept := Parents.walk_kept (keep := []) walk init.host.foreign (by decide +kernel)
    obtain ⟨_,t,ys,_,held,out,_⟩ := sent.unpack (keep := []) rfl
    exact ambient_constant ⟨t,ys,held,out⟩
      ((kept.globals idx).trans ((saved.globals idx).trans (got (by decide))))
  obtain ⟨_,earlier,walk⟩ := prior.segment (srcPC := 519) (pcs := Parents.nandTail)
    Parents.nand_closed.2 (by decide) rfl
  have saved := Parents.nand_preserved init.host.foreign init.host.drops init.host.boxes earlier
  have kept := Parents.walk_kept (keep := []) walk init.host.foreign (by decide +kernel)
  obtain ⟨_,t,ys,_,held,out,_⟩ := sent.unpack (keep := []) rfl
  exact ambient_constant ⟨t,ys,held,out⟩
    ((kept.globals idx).trans ((saved.globals idx).trans (got (by decide))))

theorem KeyOrigin.batch_word (init : KeyOrigin lib entry packet k)
    (word : StartedWord entry idx n)
    (seen : Reach lib pick entry 20 x mem xs ans y a) :
    enter 20 mem xs (.global idx) = .bits n := by
  obtain ⟨i,j,_,_,_,_,_,_,parent,batch,_,call⟩ :=
    parent_frame seen (by cases entry.api <;> decide)
  change (i == 18 && j == 0) = true at batch
  simp only [Bool.and_eq_true,beq_iff_eq] at batch
  obtain ⟨rfl,rfl⟩ := batch
  obtain ⟨here,before,sent⟩ := call
  obtain rfl := relay_starts (solo := false) before
  obtain ⟨_,t,ys,_,held,out,_⟩ := sent.unpack (keep := []) rfl
  exact ambient_constant ⟨t,ys,held,out⟩ (init.relay_word word parent)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
