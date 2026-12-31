module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcForwardChoice

@[expose] public section
/-!
# Locate the actual hash child selected by the table block and each wrapper
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcForwardRoute

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End)
open HayateRustUllbcHeap (Heap Datum Address)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcDigestReturns (ready)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcDriver (Handler Receipt Next block run call invoke)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcForwardSites (Selected sends)
open HayateRustUllbcForwardTransfer (checked_sites transition)
open HayateRustUllbcForwardFrames (raw Held args initial)
open HayateRustUllbcForwardArguments (AtCall liftArgs blockArgs)
open HayateRustUllbcCall (Request Reply prepare prepared)
open HayateRustUllbcStack (Imports handler Frame)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcMirror (enter)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 25000

variable {S : Type} {lib : Imports S} {h : Handler S} {cleanup : Dispose}
    {i j k n d gas fuel depth : Nat} {pc : Option Nat} {bb : BasicBlock}
    {mem base cur after post : Heap} {r : Next S} {s t : S} {xs : List Datum}
    {inv : Invocation} {req : Request} {ans : Reply} {p q : Address}
    {mode idx size len : Nat}

open HayateRustUllbcForwardChoice (first second proceed)
open HayateRustUllbcForwardResult (Called child)
variable {b : Bool}
local notation "blockId" => tableBlock.id

def step (b : Bool) (size : Nat) :=
  if b then 1 else if size = 1 then 5 else 6

def target (b : Bool) (size : Nat) :=
  if b then helper83.id else if size = 1 then helper111.id else helper97.id

theorem table (safe : SafeDrop cleanup) (small : size < 2^64)
    (ran : run (handler lib cleanup fuel depth) cleanup blockId gas (some 0)
      (enter blockId base (args b.toNat p idx size q len)) s = some (post,t)) :
    ∃ cur, Held base cur blockId (args b.toNat p idx size q len) ∧
      Called lib cleanup fuel depth blockId (step b size) (target b size) cur post := by
  have sel : Selected blockId := by unfold Selected; decide +kernel
  obtain ⟨_,r,a,tail⟩ := proceed ran
  have held := HayateRustUllbcForwardFrames.zero (initial _ _ _) a
  rw [first (initial _ _ _) a] at tail
  cases b with
  | true =>
    exact ⟨_,held,child safe sel (k := helper83.id) (j := 1) rfl tail⟩
  | false =>
    obtain ⟨_,r',c,next⟩ := proceed tail
    have install := HayateRustUllbcForwardFrames.two held c
    rw [second held small c] at next
    refine ⟨_,install,?_⟩
    by_cases unit₀ : size = 1
    · rw [ite_eq_left unit₀] at next
      simp only [step,target,Bool.false_eq_true,ite_false,unit₀,ite_true]
      exact child safe sel rfl next
    rw [ite_eq_right unit₀] at next
    simp only [step,target,Bool.false_eq_true,ite_false,ite_eq_right unit₀]
    exact child safe sel rfl next

theorem lift (safe : SafeDrop cleanup)
    (ran : run (handler lib cleanup fuel depth) cleanup helper83.id gas (some 0)
      (enter helper83.id base xs) s = some (post,t)) :
    Called lib cleanup fuel depth helper83.id 0 helper97.id (enter helper83.id base xs) post :=
  child safe (by unfold Selected; decide +kernel) rfl ran

theorem base_block (safe : SafeDrop cleanup)
    (ran : run (handler lib cleanup fuel depth) cleanup helper111.id gas (some 0)
      (enter helper111.id base xs) s = some (post,t)) :
    Called lib cleanup fuel depth helper111.id 0 helper116.id (enter helper111.id base xs) post :=
  child safe (by unfold Selected; decide +kernel) rfl ran

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcForwardRoute
