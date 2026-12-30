module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleLengths

@[expose] public section
/-!
# Initialize the Merkle index loop with the actual wrapping shift
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleCursor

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
open HayateRustUllbcMerkleLengths (word_ne checked_length)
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
structure Cursor (base : Heap) (l : Layout) (k : Nat) (mem : Heap)
    : Prop extends Context base l mem where
  shallow : l.height ≤ 32
  bound : k ≤ l.ids.length
  limit : mem (.localSlot 15) = .bits (2^l.height)
  index : mem (.localSlot 17) = .bits k

theorem Cursor.word (c : Cursor base l k mem) : k < 2^64 :=
  Nat.lt_of_le_of_lt c.bound c.valid.count

theorem Cursor.cap (c : Cursor base l k mem) : 2^l.height < 2^64 :=
  Nat.pow_lt_pow_right (by decide) (Nat.lt_of_le_of_lt c.shallow (by decide))

theorem Cursor.keep (c : Cursor base l k mem) (out : Heap) (im : Mirror base out)
    (h₁ : out (.localSlot 1) = .pointer (address push l.root) none)
    (h₂ : out (.localSlot 2) = .bits l.height)
    (h₃ : out (.localSlot 3) = .pointer (address push l.indices) (some l.ids.length))
    (h₄ : out (.localSlot 4) = .pointer (address push l.digests) (some l.size))
    (h₅ : out (.localSlot 5) = .pointer (address push l.proof) none)
    (cap : out (.localSlot 15) = .bits (2^l.height))
    (index : out (.localSlot 17) = .bits k) :
    Cursor base l k out :=
  ⟨c.preserve _ im h₁ h₂ h₃ h₄ h₅,c.shallow,c.bound,cap,index⟩

def saved (mem : Heap) (l : Layout) (k : Nat) :=
  edit (edit mem l.params) [(15,.bits (2^l.height)),(17,.bits k)]

theorem Cursor.installed (c : Cursor base l k mem) : saved mem l k = mem := by
  rw [saved,c.ready]
  simp only [edit,List.foldl_cons,List.foldl_nil]
  rw [overwrite c.limit,overwrite c.index]
theorem shifted (small : d ≤ 32) :
    (HayateRustWordEval.apply (BitVec.ofNat 64 1) (BitVec.ofNat 64 d) .shl).toNat = 2^d := by
  have short : d < 64 := by omega
  rw [HayateRustWordEval.apply,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show d < 2^64 by omega),Nat.mod_eq_of_lt short,
    Nat.mod_eq_of_lt (show 1 < 2^64 by decide),Nat.shiftLeft_eq,Nat.one_mul,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) short)]

theorem start (ctx : Context base l mem) (small : l.height ≤ 32)
    (ran : block h cleanup method (raw 13) mem s = some r) :
    r.pc = some 14 ∧ Cursor base l 0 r.heap := by
  rw [← ctx.ready] at ran
  cases ran
  refine ⟨rfl,ctx.preserve _ ?_ rfl rfl rfl rfl rfl,small,Nat.zero_le _,?_,rfl⟩
  · intro root
    refine Eq.trans ?_ (ctx.image root)
    cases root <;> rfl
  · rw [← shifted small]
    rfl

theorem started (ctx : Context base l mem)
    (ok : Accept (service eval p orders env cleanup fuel depth) cleanup gas (some 0) mem s) :
    l.ids ≠ [] ∧ l.ids.length = l.size ∧ ∃ n after t, Cursor base l 0 after ∧
      Accept (service eval p orders env cleanup fuel depth) cleanup n (some 14) after t := by
  obtain ⟨small,_,_,_,ctx,ok⟩ := checked_depth ctx ok
  obtain ⟨full,_,_,_,ctx,ok⟩ := checked_nonempty ctx ok
  obtain ⟨same,_,_,_,ctx,ok⟩ := checked_length ctx ok
  obtain ⟨n,r,_,ran,tail⟩ := proceed ok
  obtain ⟨go,cur⟩ := start ctx small ran
  rw [go] at tail
  exact ⟨full,same,n,r.heap,r.state,cur,tail⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleCursor
