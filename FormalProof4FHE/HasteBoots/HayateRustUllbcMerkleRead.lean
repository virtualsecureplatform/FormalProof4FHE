module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleBounds

@[expose] public section
/-!
# Read a checked usize directly from the caller's index slice
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleRead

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
open HayateRustUllbcMerkleCursor
open HayateRustUllbcMerkleTests
open HayateRustUllbcMerkleBreaks
open HayateRustUllbcMerkleBounds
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
theorem words (ctx : Context base l mem) :
    (Address.slice (address push l.indices) l.ids.length).load mem =
      some (.array (l.ids.map Datum.bits)) := by
  change (address push (Address.slice l.indices l.ids.length)).load mem = _
  rw [ctx.image.load,ctx.valid.loaded]
  simp only [Option.map_some,value,map_eq,List.map_map]
  rfl

def atIndex (d : Nat) := Place.index (.deref (.slot 3 30710) 30708) (.copy d 827) 827

theorem index_read (ctx : Context base l mem) (arg : mem (.localSlot d) = .bits n)
    (lt : n < l.ids.length) :
    HayateRustUllbcHeap.read mem (atIndex d) = some (.bits l.ids[n]) := by
  have ptr : HayateRustUllbcHeap.address mem (atIndex d) =
      some (.element (.slice (address push l.indices) l.ids.length) n) := by
    simp only [atIndex,HayateRustUllbcHeap.address,HayateRustUllbcHeap.position,
      Address.load,ctx.ids,arg,Datum.present,Datum.target,Datum.bits?,Option.bind_eq_bind,
      Option.bind_some]
    rfl
  rw [HayateRustUllbcHeap.read,ptr,Option.bind_eq_bind,Option.bind_some,Address.load,words ctx]
  simp only [Option.bind_eq_bind,Option.bind_some,Datum.elements,List.getElem?_map,
    List.getElem?_eq_getElem lt,Option.map_some]
  rfl

theorem copied (ctx : Context base l mem) (arg : mem (.localSlot d) = .bits n)
    (lt : n < l.ids.length) (j : Nat) :
    step mem (.assign (.slot j 827) (.use (.copy (atIndex d)) true)) =
      some (replace mem (.localSlot j) (.bits l.ids[n])) := by
  have arg₀ : take mem (.copy (atIndex d)) = some (.bits l.ids[n],mem) := by
    change (HayateRustUllbcHeap.read mem (atIndex d)).bind _ = _
    rw [index_read ctx arg lt]
    rfl
  rw [step,assign,evaluate,arg₀]
  rfl

theorem word_ge (small : x < 2^64) (short : y < 2^64) :
    (HayateRustWordEval.apply (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) .ge).toNat =
      (decide (x ≥ y)).toNat := by
  rw [HayateRustWordEval.apply,HayateRustWordEval.flag_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt short]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleRead
