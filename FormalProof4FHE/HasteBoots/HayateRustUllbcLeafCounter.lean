module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafCount

@[expose] public section
/-!
# Prove the table hashing loop uses the actual 64-bit slice length
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafCounter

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
open HayateRustUllbcLeafSlots
open HayateRustUllbcVectorSites (raw)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcLeafBorrow (empty appended computed finished reserved)
open HayateRustUllbcGuardRun (continuation)
open HayateRustUllbcRelocate (value push pop map_eq back)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcWriteback (reply reply_iff)
open HayateRustUllbcLocalLibrary (restrict)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (scheduled)
open HayateRustUllbcGroupSlice (flag flag_lt)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcLeafReturns (advance)
open HayateRustUllbcLeafBorrow (entered pushCall)
open HayateRustUllbcLeafCount
open HayateRustUllbcHeap (operand)
open HayateRustUllbcRvalue (binary)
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
def ready (mem : Heap) (k : Nat) :=
  let m := replace (replace mem (.localSlot 24) .vacant) (.localSlot 25) .vacant
  replace (replace (replace m (.localSlot 25) (.bits k)) (.localSlot 26) .vacant)
    (.localSlot 27) .vacant

theorem measuring (idx : mem (.localSlot 23) = .bits k)
    (src : mem (.localSlot 5) = .pointer addr (some n)) :
    measure.body.foldlM step mem =
      some (replace (ready mem k) (.localSlot 27) (.pointer addr (some n))) := by
  let m := replace (replace mem (.localSlot 24) .vacant) (.localSlot 25) .vacant
  let cp := Step.assign (.slot 25 827) (.use (.copy (.slot 23 827)) true)
  have copy : step m cp = some (replace m (.localSlot 25) (.bits k)) := by
    have get : take m (.copy (.slot 23 827)) = some (.bits k,m) := by
      change (mem (.localSlot 23)).present.bind (fun x => some (x,m)) = _
      rw [idx]
      rfl
    rw [step,assign,evaluate,get]
    rfl
  change (step m cp).bind _ = _
  rw [copy]
  let bor := Step.assign (.slot 27 60708) (.ref .shared (.deref (.slot 5 43439) 30708)
    (.copy (.metadata (.slot 5 43439) 827)))
  change (step (ready mem k) bor).bind _ = _
  have eq : step (ready mem k) bor =
      some (replace (ready mem k) (.localSlot 27) (.pointer addr (some n))) :=
    HayateRustUllbcTableBorrows.reborrow (mem := ready mem k) (src := 5) src
  rw [eq]
  rfl

theorem measured (before : Counting read addr n (some 20) mem)
    (ran : Run eval p orders read env cleanup fuel depth measure mem s = some r) :
    Cursor n r.pc r.heap := by
  have count : mem (.localSlot 23) = .bits (size mem) ∧ size mem ≤ n % 2^64 := before.count
  unfold Run at ran
  rw [block,measuring count.1 (before.src (by decide +kernel))] at ran
  cases ran
  exact ⟨count.1,count.2,rfl,rfl⟩
theorem move_bits {ty : Nat} (value : mem (.localSlot d) = .bits k) :
    take mem (.move (.slot d ty)) = some (.bits k,replace mem (.localSlot d) .vacant) := by
  have eq : operand mem (.move (.slot d ty)) = some (.bits k) := by
    change (mem (.localSlot d)).present = _
    rw [value]
    rfl
  rw [take,eq]
  rfl

def compared (mem : Heap) (v : Nat) :=
  let m := replace (replace mem (.localSlot 27) .vacant) (.localSlot 25) .vacant
  replace (replace m (.localSlot 26) .vacant) (.localSlot 24) (.bits v)

theorem comparing (x : mem (.localSlot 25) = .bits k)
    (y : mem (.localSlot 26) = .bits n) :
    test.body.foldlM step mem = some (compared mem (flag k n)) := by
  let m := replace mem (.localSlot 27) .vacant
  let m' := replace m (.localSlot 25) .vacant
  let op := Step.assign (.slot 24 2098) (.binary .lt (.move (.slot 25 827)) (.move (.slot 26 827)))
  change (step m op).bind _ = _
  have a := move_bits (mem := m) (d := 25) (ty := 827) x
  have b := move_bits (mem := replace m (.localSlot 25) .vacant) (d := 26) (ty := 827) y
  have comparison : binary m .lt (.move (.slot 25 827)) (.move (.slot 26 827)) =
      some (.bits (flag k n),replace m' (.localSlot 26) .vacant) := by
    simp only [binary,a,b,Option.bind_eq_bind,Option.bind_some]
    rfl
  rw [step,assign,evaluate,comparison]
  rfl

theorem tested (before : Cursor n (some 23) mem)
    (ran : Run eval p orders read env cleanup fuel depth test mem s = some r) :
    Cursor n r.pc r.heap := by
  change mem (.localSlot 23) = .bits (size mem) ∧ size mem ≤ n % 2^64 ∧
      mem (.localSlot 25) = .bits (size mem) ∧ mem (.localSlot 26) = .bits n at before
  obtain ⟨idx,le,x,y⟩ := before
  unfold Run at ran
  rw [block,comparing x y] at ran
  have bound := Nat.lt_of_le_of_lt le (Nat.mod_lt _ (show 0 < 2^64 by decide))
  have exact₀ := Nat.mod_eq_of_lt bound
  rcases Nat.lt_or_eq_of_le le with lt|eq
  · have lt₀ : (BitVec.ofNat 64 (size mem)).toNat < (BitVec.ofNat 64 n).toNat := by
      change size mem % 2^64 < n % 2^64
      rwa [exact₀]
    have cmp : flag (size mem) n = 1 := by
      simp only [flag,HayateRustWordEval.apply,decide_eq_true lt₀]
      rfl
    rw [cmp] at ran
    cases ran
    exact ⟨idx,lt⟩
  have ge : ¬(BitVec.ofNat 64 (size mem)).toNat < (BitVec.ofNat 64 n).toNat := by
    change ¬size mem % 2^64 < n % 2^64
    rw [exact₀,eq]
    exact Nat.lt_irrefl _
  have cmp : flag (size mem) n = 0 := by
    simp only [flag,HayateRustWordEval.apply,decide_eq_false ge]
    rfl
  rw [cmp] at ran
  cases ran
  exact eq
theorem nonwrapping (bound : k+1 < 2^64) :
    (BitVec.ofNat 64 k + BitVec.ofNat 64 1).toNat = k+1 := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show k < 2^64 by omega),
    Nat.mod_eq_of_lt (show 1 < 2^64 by decide),Nat.mod_eq_of_lt bound]

def cleared (mem : Heap) :=
  let m := replace (replace (replace mem (.localSlot 44) .vacant)
    (.localSlot 43) .vacant) (.localSlot 56) .vacant
  replace (replace (replace m (.localSlot 54) .vacant)
    (.localSlot 48) .vacant) (.localSlot 42) .vacant

theorem incremented (before : Cursor n (some 42) mem)
    (ran : Run eval p orders read env cleanup fuel depth increment mem s = some r) :
    Cursor n r.pc r.heap := by
  change ∃ idx, mem (.localSlot 23) = .bits idx ∧ size mem = idx+1 ∧
    size mem ≤ n % 2^64 at before
  obtain ⟨idx,get,eq,le⟩ := before
  have bound := Nat.lt_of_le_of_lt le (Nat.mod_lt _ (show 0 < 2^64 by decide))
  rw [eq] at bound
  let m := cleared mem
  let op := Step.assign (.slot 23 827)
    (.binary .wrapAdd (.copy (.slot 23 827)) (.lit (.uint .usize 1) 827))
  have read : take m (.copy (.slot 23 827)) = some (.bits idx,m) := by
    change (mem (.localSlot 23)).present.bind (fun x => some (x,m)) = _
    rw [get]
    rfl
  have plus : binary m .wrapAdd (.copy (.slot 23 827)) (.lit (.uint .usize 1) 827) =
      some (.bits (size mem),m) := by
    rw [eq,← nonwrapping bound]
    rw [binary,read]
    rfl
  have body₀ : increment.body.foldlM step mem = some (replace (replace m
      (.localSlot 23) (.bits (size mem))) (.localSlot 24) .vacant) := by
    change (step m op).bind _ = _
    rw [step,assign,evaluate,plus]
    rfl
  unfold Run at ran
  rw [block,body₀] at ran
  cases ran
  exact ⟨rfl,le⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafCounter
