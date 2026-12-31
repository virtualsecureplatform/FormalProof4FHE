module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcForwardResult

@[expose] public section
/-!
# Read the table hash mode and member count from the two Rust branches
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcForwardChoice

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

open HayateRustUllbcExit (branch)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcForwardControl (unitSize unit_eq)
local notation "fn" => tableBlock.id

theorem first {b : Bool} (held : Held base mem fn (args b.toNat p idx size q len))
    (ran : block h cleanup fn (raw fn 0) mem s = some r) :
    r.pc = some (if b then 1 else 2) := by
  have a : mem (.localSlot 1) = .bits b.toNat := held.one
  rw [← overwrite a] at ran
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw fn 0).exit = .bool (.move (.slot 6 2098)) 1 2 := rfl
  rw [term] at go
  rcases branch go with ⟨got,pc₀⟩|⟨got,pc₀⟩
  · have bit : b.toNat = 0 := (Prod.mk.inj (Option.some.inj got)).1
    rw [pc₀]
    cases b <;> first | contradiction | rfl
  have bit : b.toNat = 1 := (Prod.mk.inj (Option.some.inj got)).1
  rw [pc₀]
  cases b <;> first | contradiction | rfl

theorem second (held : Held base mem fn (args mode p idx size q len))
    (small : size < 2^64) (ran : block h cleanup fn (raw fn 2) mem s = some r) :
    r.pc = some (if size = 1 then 5 else 6) := by
  have a : mem (.localSlot 4) = .bits size := held.four
  rw [← overwrite a] at ran
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw fn 2).exit = .bool (.move (.slot 10 2098)) 5 6 := rfl
  rw [term] at go
  rcases branch go with ⟨got,pc₀⟩|⟨got,pc₀⟩
  · have bit : unitSize size = 0 := (Prod.mk.inj (Option.some.inj got)).1
    rw [unit_eq small] at bit
    rw [pc₀,ite_eq_right (by intro eq₀; subst size; contradiction)]
  have bit : unitSize size = 1 := (Prod.mk.inj (Option.some.inj got)).1
  rw [unit_eq small] at bit
  rw [pc₀,ite_eq_left (by simpa using bit)]

theorem proceed (ran : run h cleanup i gas (some j) mem s = some (post,t)) :
    ∃ n r, block h cleanup i (raw i j) mem s = some r ∧
      run h cleanup i n r.pc r.heap r.state = some (post,t) := by
  cases gas with
  | zero => contradiction
  | succ n =>
    obtain ⟨_,r,hit,step,tail⟩ := HayateRustUllbcDriver.split ran
    exact ⟨n,r,by rw [raw,hit]; exact step,tail⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcForwardChoice
