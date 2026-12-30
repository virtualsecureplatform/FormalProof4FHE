module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleDepth

@[expose] public section
/-!
# Tie the empty-query rejection to the real slice argument
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleEmpty

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Operand Place)
open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcDriver (Handler Receipt call invoke block run Next)
open HayateRustUllbcStack (Frame Imports handler)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcTableServices (Eval helpers)
open HayateRustUllbcSliceServices (install)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcMove (take)
open HayateRustUllbcStore (replace)
open HayateRustUllbcRelocate (value push address map_eq)
open HayateRustUllbcMirror (enter mirror Mirror)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupFields (edit edited)
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcMerkleEntry
open HayateRustUllbcMerkleDepth (reject empty mismatch finished_early checked_depth)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u fuel depth gas : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {base mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {eval : Eval} {req : Request} {cur : Heap}
    {x y z : Nat} {v : Datum} {addr : Address}
variable {l : Layout}
abbrev service (eval : Eval) (p : Local) (orders : Order S) (env : Handler S)
    (cleanup : Dispose) (fuel depth : Nat) :=
  handler (libraryFor (helpers eval (install p)) orders env) cleanup fuel depth

def emptiness : Invocation :=
  ⟨.slot 8 2098,.direct 2460 "core::slice::impl::is_empty",[.move (.slot 9 54848)]⟩

theorem testing (ctx : Context base l mem)
    (ran : block (service eval p orders env cleanup fuel depth) cleanup method (raw 2) mem s =
      some r) :
    r.pc = some 5 ∧ Context base l r.heap ∧
      r.heap (.localSlot 8) = .bits (l.ids.length == 0).toNat := by
  let m := edit mem [(7,.vacant),(8,.vacant),(9,.vacant)]
  let arg := Datum.pointer (address push l.indices) (some l.ids.length)
  let current := replace m (.localSlot 9) arg
  let moved := replace current (.localSlot 9) .vacant
  let request : Request := ⟨emptiness,.direct 2460,[arg]⟩
  have body : (raw 2).body.foldlM step mem = some current := by
    have end₀ := reborrow (mem := m) (dst := 9) (dest := 54848) (ty := 30710)
      (inner := 30708) (word := 827) (src := 3) ctx.ids
    change (step m (.assign (.slot 9 54848) (.ref .shared (.deref (.slot 3 30710) 30708)
      (.copy (.metadata (.slot 3 30710) 827))))).bind _ = _
    rw [end₀]
    rfl
  have present : source method 2 = some (raw 2) := rfl
  have term : (raw 2).exit = .call emptiness 5 4 := rfl
  have take₀ : prepare current emptiness = some (request,moved) := rfl
  have replied := HayateRustUllbcSliceServices.reading (eval := eval) (p := p)
    (orders := orders) (env := env) (cleanup := cleanup) (fuel := fuel)
    (depth := depth) (s := s) top (source_mem present) term (d := 2460) rfl take₀
    (a := address push l.indices) (n := l.ids.length) rfl
  rw [block,body] at ran
  simp only [Option.bind_eq_bind,Option.bind_some,term,call,invoke,take₀,service,replied] at ran
  cases ran
  refine ⟨rfl,ctx.preserve _ ?_ ctx.root ctx.height ctx.ids ctx.leaves ctx.proof,rfl⟩
  intro root
  refine Eq.trans ?_ (ctx.image root)
  cases root <;> rfl
theorem nonempty
    (ctx : Context base l mem) (arg : mem (.localSlot 8) = .bits (l.ids.length == 0).toNat)
    (ran : block h cleanup method (raw 5) mem s = some r) :
    r.pc = some (if l.ids.length = 0 then 6 else 7) ∧ Context base l r.heap := by
  obtain ⟨go,eq,_⟩ := tested (bb := raw 5) (d := 8) (x := 6) (y := 7) rfl
    (after := mem) rfl arg ran
  rw [eq]
  refine ⟨by simpa only [beq_iff_eq] using go,
    ctx.preserve _ ?_ ctx.root ctx.height ctx.ids ctx.leaves ctx.proof⟩
  intro root
  refine Eq.trans ?_ (ctx.image root)
  cases root <;> rfl

theorem checked_nonempty (ctx : Context base l mem)
    (ok : Accept (service eval p orders env cleanup fuel depth) cleanup gas (some 2) mem s) :
    l.ids ≠ [] ∧ ∃ n after t, Context base l after ∧
      Accept (service eval p orders env cleanup fuel depth) cleanup n (some 7) after t := by
  obtain ⟨_,r,_,ran,tail⟩ := proceed ok
  obtain ⟨go,next,bit⟩ := testing ctx ran
  rw [go] at tail
  obtain ⟨n,r,_,ran,tail⟩ := proceed tail
  obtain ⟨go,next⟩ := nonempty next bit ran
  rw [go] at tail
  split at tail
  · exact (empty tail).elim
  refine ⟨?_,n,r.heap,r.state,next,tail⟩
  intro eq
  simp [eq] at *
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleEmpty
