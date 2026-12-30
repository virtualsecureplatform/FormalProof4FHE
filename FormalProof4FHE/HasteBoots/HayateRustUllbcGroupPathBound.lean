module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGroupDigests

@[expose] public section
/-!
# Check the group index against the Merkle path slice independently
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGroupPathBound

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Operand Place)
open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcSlotEffects (intact arguments moved body exit)
open HayateRustUllbcReadOnlyCalls (Quiet keeps)
open HayateRustUllbcGuards (separate avoids follow need)
open HayateRustUllbcSeparate (writing taking)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuardTail (SafeDrop dropped later)
open HayateRustUllbcHashState (Output digest Read service Bytes)
open HayateRustUllbcCall (Reply Request prepare prepared)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcDriver (Handler Receipt call invoke block run Next)
open HayateRustUllbcStack (Frame Imports Child handler children)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcTableServices (Eval helpers)
open HayateRustUllbcReplay (Good completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcStackReturn (at_site Returned)
open HayateRustUllbcGuardMoves (original transferred)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcDigestReturns (Produced library)
open HayateRustUllbcStore (replace root_eq write)
open HayateRustUllbcVectorSites (raw)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcGroupSlice (firstBlock flag flag_lt)
open HayateRustUllbcRelocate (value push address map_eq)
open HayateRustUllbcMirror (enter mirror Mirror)
open HayateRustUllbcLeafSlots (result vector each)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcExit (asserted)
open HayateRustUllbcRvalue (borrow)
open HayateRustUllbcCallbackChild (forwarded)
open HayateRustUllbcCallbackFrame (twice)
open HayateRustUllbcGroupLayout
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupFields
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcGroupFirst (measured)
open HayateRustUllbcGroupSelect
open HayateRustUllbcGroupMembers (borrowed withMembers)
open HayateRustUllbcGroupMembers (asking)
open HayateRustUllbcGroupLeafArgs
open HayateRustUllbcExit (success)
open HayateRustUllbcLeafSlots (handlerFor)
open HayateRustUllbcGroupHashed
open HayateRustUllbcGroupUnwrap (continued)
open HayateRustUllbcGroupLayout.Layout (digests)
open HayateRustUllbcGroupDigests (sliced sliced_image collected)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u fuel depth gas : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {a : Reply} {ev : Option Receipt} {xs : List Datum}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {child : Child S} {read : Read} {e : End} {v : Datum} {z : Output}
variable {eval : Eval} {req : Request} {cur : Heap}
variable {ds : List Output} {msg : Bytes}
variable {addr : Address} {cap len : Nat}
variable {base prior : Heap} {index : Nat}
variable {l : Layout} {changes : List (Nat × Datum)}
    {ty src dst dest arg f q field inner : Nat} {mode : Bool}
variable {members : List Datum} {ans : Reply} {final changed : Heap}
def beforeBound (mem : Heap) (l : Layout) (k : Nat) (ds : List Output) :=
  edit (sliced mem l k ds) [(33,.pointer digests (some ds.length)),(35,.vacant),(37,.vacant),
    (38,.vacant),(39,.vacant),(39,.bits k)]

def pathBorrow : Step := .assign (.slot 40 85878) (.rawShared (.deref (.slot 52 85883) 65144)
  (.copy (.metadata (.slot 52 85883) 827)))

def testedPaths (mem : Heap) (l : Layout) (k : Nat) (ds : List Output) :=
  let ptr := Datum.pointer l.shift.paths (some l.np)
  edit (beforeBound mem l k ds)
    [(52,ptr),(40,ptr),(41,.bits l.np),(42,.bits (flag k l.np))]

def validated (mem : Heap) (l : Layout) (k : Nat) (ds : List Output) :=
  replace (testedPaths mem l k ds) (.localSlot 42) .vacant

theorem image (im : Mirror base mem) (l : Layout) (k : Nat) (ds : List Output) :
    Mirror base (validated mem l k ds) :=
  Layout.updated (edited (edited (sliced_image im l k ds) _) _) _ _

theorem measuring (loaded : l.Loaded base) (im : Mirror base mem) (k : Nat)
    (ds : List Output) :
    bound.body.foldlM step (sliced mem l k ds) = some (testedPaths mem l k ds) := by
  let m := sliced mem l k ds
  let t := beforeBound mem l k ds
  let u := replace t (.localSlot 52) (.pointer l.shift.paths (some l.np))
  have head : (bound.body.take 6).foldlM step m = some t := by
    have eq := reborrow (dst := 33) (dest := 85872) (ty := 85873) (inner := 48112) (word := 827)
      (show m (.localSlot 34) = .pointer digests (some ds.length) from rfl)
    change (step m (.assign (.slot 33 85872) (.ref .shared (.deref (.slot 34 85873) 48112)
      (.copy (.metadata (.slot 34 85873) 827))))).bind _ = _
    rw [eq]
    rfl
  have tail : (bound.body.drop 6).foldlM step t = some (testedPaths mem l k ds) := by
    have load : step t (copyField 52 85883 4 112060 false) = some u :=
      copy (edited (sliced_image im l k ds) _) loaded rfl rfl rfl
    have ptr : step u pathBorrow = some
        (replace u (.localSlot 40) (.pointer l.shift.paths (some l.np))) :=
      reborrow (dst := 40) (dest := 85878) (ty := 85883) (inner := 65144) (word := 827)
        (show u (.localSlot 52) = .pointer l.shift.paths (some l.np) from rfl)
    change (step t (copyField 52 85883 4 112060 false)).bind _ = _
    rw [load]
    change (step u pathBorrow).bind _ = _
    rw [ptr]
    rfl
  have plan : bound.body = bound.body.take 6 ++ bound.body.drop 6 := (List.take_append_drop ..).symm
  rw [plan,List.foldlM_append,head]
  exact tail
theorem checked (loaded : l.Loaded base) (im : Mirror base mem)
    (ran : block h cleanup worker bound (sliced mem l k ds) s = some r) :
    r.pc = some 19 ∧ r.heap = validated mem l k ds ∧ k % 2^64 < l.np % 2^64 := by
  obtain ⟨cur,next,body,called,last⟩ := completed ran
  rw [measuring loaded im] at body
  cases body
  have eq : next = testedPaths mem l k ds := (Prod.mk.inj (Option.some.inj called)).1.symm
  subst next
  have e : bound.exit = .check (.move (.slot 42 2098)) true
      (.bounds (.move (.slot 43 827)) (.copy (.slot 41 827))) 19 15 := rfl
  rw [e] at last
  obtain ⟨pc,read⟩ := asserted last
  have ok : flag k l.np = 1 := Datum.bits.inj (read_slot (d := 42) rfl read)
  obtain ⟨_,_,_,got⟩ := HayateRustUllbcExit.bits read
  exact ⟨pc,(Prod.mk.inj (Option.some.inj got)).2.symm,flag_lt ok⟩

theorem in_range (small : k < 2^64) (lt : k % 2^64 < n % 2^64) : k < n := by
  rw [Nat.mod_eq_of_lt small] at lt
  exact Nat.lt_of_lt_of_le lt (Nat.mod_le _ _)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGroupPathBound
