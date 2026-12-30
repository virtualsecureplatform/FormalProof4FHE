module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleEmpty

@[expose] public section
/-!
# Read both slice lengths and compare them as Rust machine words
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleLengths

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
open HayateRustUllbcMerkleEmpty (service checked_nonempty)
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
theorem index_length (ctx : Context base l mem)
    (ran : block h cleanup method (raw 7) mem s = some r) :
    r.pc = some 9 ∧ Context base l r.heap ∧
      r.heap (.localSlot 11) = .bits l.ids.length := by
  let m := ((raw 7).body.take 4 |>.foldlM step mem).getD mem
  have arg := reborrow (mem := m) (dst := 12) (dest := 54849) (ty := 30710)
    (inner := 30708) (word := 827) (src := 3) ctx.ids
  have body : (raw 7).body.foldlM step mem =
      some (replace m (.localSlot 12) (.pointer (address push l.indices) (some l.ids.length))) := by
    change (step m (.assign (.slot 12 54849) (.ref .shared (.deref (.slot 3 30710) 30708)
      (.copy (.metadata (.slot 3 30710) 827))))).bind _ = _
    rw [arg]
    rfl
  rw [block,body] at ran
  cases ran
  refine ⟨rfl,ctx.preserve _ ?_ ctx.root ctx.height ctx.ids ctx.leaves ctx.proof,rfl⟩
  intro root
  refine Eq.trans ?_ (ctx.image root)
  cases root <;> rfl
theorem leaf_length (ctx : Context base l mem)
    (first : mem (.localSlot 11) = .bits l.ids.length)
    (ran : block h cleanup method (raw 9) mem s = some r) :
    r.pc = some 11 ∧ Context base l r.heap ∧
      r.heap (.localSlot 13) = .bits l.size ∧
      r.heap (.localSlot 11) = .bits l.ids.length := by
  let m := ((raw 9).body.take 3 |>.foldlM step mem).getD mem
  have arg := reborrow (mem := m) (dst := 14) (dest := 74814) (ty := 55703)
    (inner := 48112) (word := 827) (src := 4) ctx.leaves
  have body : (raw 9).body.foldlM step mem =
      some (replace m (.localSlot 14) (.pointer (address push l.digests) (some l.size))) := by
    change (step m (.assign (.slot 14 74814) (.ref .shared (.deref (.slot 4 55703) 48112)
      (.copy (.metadata (.slot 4 55703) 827))))).bind _ = _
    rw [arg]
    rfl
  rw [block,body] at ran
  cases ran
  refine ⟨rfl,ctx.preserve _ ?_ ctx.root ctx.height ctx.ids ctx.leaves ctx.proof,rfl,first⟩
  intro root
  refine Eq.trans ?_ (ctx.image root)
  cases root <;> rfl
theorem word_ne (small : x < 2^64) (short : y < 2^64) :
    (HayateRustWordEval.apply (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) .ne).toNat =
      (x != y).toNat := by
  rw [HayateRustWordEval.apply,HayateRustWordEval.flag_eq]
  by_cases eq : x = y
  · subst x; simp
  have diff : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := by
    intro same
    have e := congrArg BitVec.toNat same
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt short] at e
    exact eq e
  rw [show (BitVec.ofNat 64 x != BitVec.ofNat 64 y) = true from bne_iff_ne.mpr diff,
    show (x != y) = true from bne_iff_ne.mpr eq]

theorem comparing (ctx : Context base l mem)
    (first : mem (.localSlot 11) = .bits l.ids.length) (second : mem (.localSlot 13) = .bits l.size)
    (ran : block h cleanup method (raw 11) mem s = some r) :
    r.pc = some (if l.ids.length ≠ l.size then 12 else 13) ∧ Context base l r.heap := by
  let before := edit mem [(11,.bits l.ids.length),(13,.bits l.size)]
  let m := ((raw 11).body.foldlM step before).getD mem
  have e : before = mem := by
    simp only [before,edit,List.foldl_cons,List.foldl_nil]
    rw [overwrite first,overwrite second]
  have body : (raw 11).body.foldlM step mem = some m := by
    conv => lhs; rw [← e]
    rfl
  have bit : m (.localSlot 10) = .bits (l.ids.length != l.size).toNat := by
    rw [← word_ne ctx.valid.count ctx.valid.size]
    rfl
  obtain ⟨go,eq,_⟩ := tested (d := 10) (x := 12) (y := 13) rfl body bit ran
  rw [eq]
  refine ⟨by simpa using go,ctx.preserve _ ?_ ctx.root ctx.height ctx.ids ctx.leaves ctx.proof⟩
  intro root
  refine Eq.trans ?_ (ctx.image root)
  cases root <;> rfl
theorem checked_length (ctx : Context base l mem) (ok : Accept h cleanup gas (some 7) mem s) :
    l.ids.length = l.size ∧ ∃ n after t, Context base l after ∧
      Accept h cleanup n (some 13) after t := by
  obtain ⟨_,r,_,ran,tail⟩ := proceed ok
  obtain ⟨go,ctx,first⟩ := index_length ctx ran
  rw [go] at tail
  obtain ⟨_,r,_,ran,tail⟩ := proceed tail
  obtain ⟨go,ctx,second,first⟩ := leaf_length ctx first ran
  rw [go] at tail
  obtain ⟨n,r,_,ran,tail⟩ := proceed tail
  obtain ⟨go,ctx⟩ := comparing ctx first second ran
  rw [go] at tail
  split at tail
  · exact (mismatch tail).elim
  exact ⟨by omega,n,r.heap,r.state,ctx,tail⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleLengths
