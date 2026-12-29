module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTableInput

@[expose] public section
/-!
# Execute the table slice length and into_par_iter blocks on the actual frame
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTableRange

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation Place Step Operand)
open HayateRustUllbcHeap (Datum Heap Address Root read)
open HayateRustUllbcStore (replace)
open HayateRustUllbcRelocate (push value address)
open HayateRustUllbcMirror (mirror enter argument)
open HayateRustUllbcConditions (source)
open HayateRustUllbcWorkerInputs (Plan)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcStack (handler)
open HayateRustUllbcDriver (Handler Receipt Next block invoke)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcCall (Request prepare)
open HayateRustUllbcTableInput
open HayateRustUllbcRvalue (step assign)
open HayateRustUllbcMove (take)
open HayateRustUllbcStore (write)
open HayateRustUllbc (Value)
open HayateRustUllbcDriver (call)
open HayateRustUllbcExit (leave)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {n j i k d fuel depth : Nat}
    {mem after out : Heap} {s t : S} {req : Request} {inv : Invocation} {bb : BasicBlock}
    {p : Local} {orders : Order S} {env h : Handler S} {cleanup : Dispose}
    {a b : Address} {xs : List Datum} {r : Next S} {ev : Option Receipt}
def borrowed (mem : Heap) (a : Address) (n : Nat) :=
  replace (replace (allocated mem) (.localSlot 14) (.pointer a (some n)))
    (.localSlot 8) (.pointer a (some n))

theorem length_body (loaded : read (allocated mem) field = some (.pointer a (some n))) :
    lengthBlock.body.foldlM step mem = some (borrowed mem a n) := by
  let m := allocated mem
  let use := Step.assign (.slot 14 74037) (.use (.copy field) false)
  let m' := replace m (.localSlot 14) (.pointer a (some n))
  have set : step m use = some m' := by
    change assign m (.slot 14 74037) (.use (.copy field) false) = _
    have get : take m (.copy field) = some (.pointer a (some n),m) := by
      change (read (allocated mem) field).bind (fun x => some (x,m)) = _
      rw [loaded]
      rfl
    rw [assign,HayateRustUllbcRvalue.evaluate,get]
    rfl
  change (step m use).bind _ = _
  have borrow : HayateRustUllbcRvalue.borrow m' (.deref (.slot 14 74037) 65134)
      (.copy (.metadata (.slot 14 74037) 827)) = some (.pointer a (some n),m') := by
    change (if n ≤ n then some (Datum.pointer a (some n),m') else none) = _
    rw [ite_eq_left (Nat.le_refl n)]
  rw [set]
  simp only [Option.bind_some,List.foldlM_cons,List.foldlM_nil,step,assign,
    HayateRustUllbcRvalue.evaluate,borrow,Option.bind_eq_bind]
  rfl
theorem measured (ok : Loaded mem n)
    (ran : block h cleanup tablePaths.id lengthBlock mem s = some r) :
    r.pc = some 2 ∧ r.heap (.localSlot 7) = .bits n ∧ r.state = s ∧ r.receipt = none := by
  obtain ⟨a,loaded⟩ := ok
  rw [block,length_body loaded] at ran
  cases ran
  exact ⟨rfl,rfl,rfl,rfl⟩

def interval (n : Nat) := Datum.data workerRange none [.bits 0,.bits n]

def rangeMem (mem : Heap) (n : Nat) :=
  replace (replace (replace mem (.localSlot 8) .vacant) (.localSlot 7) .vacant)
    (.localSlot 6) (interval n)

theorem range_body (slot : mem (.localSlot 7) = .bits n) :
    rangeBlock.body.foldlM step mem =
      some (replace (rangeMem mem n) (.localSlot 7) .vacant) := by
  let m := replace mem (.localSlot 8) .vacant
  have move : take m (.move (.slot 7 827)) = some (.bits n,replace m (.localSlot 7) .vacant) := by
    have at₇ : HayateRustUllbcHeap.operand m (.move (.slot 7 827)) = some (.bits n) := by
      change (mem (.localSlot 7)).present = some (.bits n)
      rw [slot]
      rfl
    rw [take,at₇]
    rfl
  have agg : step m (.assign (.slot 6 8480) (.aggregate (.data 169 none)
      [.lit (.uint .usize 0) 827,.move (.slot 7 827)])) = some (rangeMem mem n) := by
    have all : HayateRustUllbcMove.takeAll m
        [.lit (.uint .usize 0) 827,.move (.slot 7 827)] =
        some ([.bits 0,.bits n],replace m (.localSlot 7) .vacant) := by
      have lit : take m (.lit (.uint .usize 0) 827) = some (.bits 0,m) := rfl
      simp only [HayateRustUllbcMove.takeAll,lit,Option.bind_eq_bind,Option.bind_some,move]
      rfl
    rw [step,assign,HayateRustUllbcRvalue.evaluate,all]
    rfl
  change (step m (.assign (.slot 6 8480) (.aggregate (.data 169 none)
      [.lit (.uint .usize 0) 827,.move (.slot 7 827)]))).bind _ = _
  rw [agg]
  rfl
theorem converted (slot : mem (.localSlot 7) = .bits n)
    (ran : block (handler (libraryFor p orders env) cleanup fuel depth)
      cleanup tablePaths.id rangeBlock mem s = some r) :
    r.pc = some 4 ∧ r.heap (.localSlot 5) = interval n ∧ r.state = s := by
  rw [block,range_body slot] at ran
  cases ran
  exact ⟨rfl,rfl,rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTableRange
