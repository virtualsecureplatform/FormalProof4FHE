module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcCallbackBank

@[expose] public section
/-!
# Recover the group slice through the original table and the three Rust frames
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGroupSlice

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation Place Step Operand)
open HayateRustUllbcHeap (Datum Heap Address Root read)
open HayateRustUllbcStore (replace write)
open HayateRustUllbcRelocate (push value address)
open HayateRustUllbcMirror (mirror enter argument)
open HayateRustUllbcConditions (source source_mem)
open HayateRustUllbcDriver (Handler Receipt Next block invoke run call)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcCall (Request Reply prepare)
open HayateRustUllbcRvalue (step assign borrow)
open HayateRustUllbcMove (take)
open HayateRustUllbcStack (handler Frame Imports)
open HayateRustUllbcParallel (accepted)
open HayateRustUllbcTableBorrows (captures)
open HayateRustUllbcTableEnvironment (Bound args)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcPrivateImage (Words)
open HayateRustCalls (Call)
open HayateRustUllbcCallbackFrame
open HayateRustUllbcStackReturn (Returned at_site result)
open HayateRustUllbcExit (leave)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcCallbackOperands (verify term prepared visible moved values)
open HayateRustUllbcWriteback (reply_iff paths Updates)
open HayateRustUllbcStore (root_eq)
open HayateRustUllbcCallbackChild (forwarded forwarded_call)
open HayateRustUllbcTableInput (Input)
open HayateRustUllbcTableFrames (callbacks)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcReplay (Good)
open HayateRustUllbcTableGroups (doubly_relocated)
open HayateRustUllbcRvalue (evaluate)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcExit (asserted)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {i j k n len x y u gas d fuel depth : Nat} {a b : Address}
    {mem host after post out init : Heap} {c : Call α} {xs : List Datum}
    {s t : S} {r : Next S} {ans : Reply} {lib : Imports S} {cleanup : Dispose}
    {req : Request} {inv : Invocation} {ev : Option Receipt}
variable {cur : Heap}
variable {h : Handler S} {changed last : Heap}
variable {p : Local} {env : Handler S} {orders : Order S}
variable {groups : Address}
def firstBlock := tableWorker.ullbc.blocks[0]'(by decide +kernel)
def located (a : Address) := address push (twice a)

def copied (after : Heap) (a b : Address) (len x y k : Nat) :=
  let start := enter tableWorker.id after (values a b len x y k)
  ((firstBlock.body.take 21).foldlM step start).getD start

def tableField : Place :=
  .field (.deref (.slot 1 73996) 65129) (.adt 1108 none) 2 112057

def receive : Step := .assign (.slot 47 85880) (.use (.copy tableField) false)
theorem reading (base : Mirror mem host) (next : Mirror host after)
    (field : (Address.field a (.adt 1108 none) 2).load mem =
      some (.pointer groups (some n))) :
    read (copied after a b len x y k) tableField =
      some (.pointer (located groups) (some n)) := by
  have same : Mirror after (copied after a b len x y k) := by
    intro root
    refine Eq.trans ?_ (mirror tableWorker.id after (values a b len x y k) root)
    cases root <;> rfl
  have initial := doubly_relocated base next (.field a (.adt 1108 none) 2)
  rw [field] at initial
  have eq := same.load (twice (.field a (.adt 1108 none) 2))
  rw [initial] at eq
  have ptr : copied after a b len x y k (.localSlot 1) = .pointer (located a) none := rfl
  simp only [HayateRustUllbcHeap.read,tableField,HayateRustUllbcHeap.address,Option.bind_eq_bind,Option.bind_some,
    Address.load,ptr,Datum.present,Datum.target]
  exact eq

theorem field_step (loaded : read cur tableField = some (.pointer groups (some n))) :
    step cur receive = some (replace cur (.localSlot 47) (.pointer groups (some n))) := by
  have get : take cur (.copy tableField) = some (.pointer groups (some n),cur) := by
    change (read cur tableField).bind (fun z => some (z,cur)) = _
    rw [loaded]
    rfl
  rw [receive,step,assign,evaluate,get]
  rfl

def borrowSlice : Step := .assign (.slot 10 85870)
  (.rawShared (.deref (.slot 47 85880) 65134) (.copy (.metadata (.slot 47 85880) 827)))

theorem borrow_step (mem : Heap) (groups : Address) (n : Nat) :
    let cur := replace mem (.localSlot 47) (.pointer groups (some n))
    step cur borrowSlice = some (replace cur (.localSlot 10) (.pointer groups (some n))) := by
  intro cur
  have eq : borrow cur (.deref (.slot 47 85880) 65134)
      (.copy (.metadata (.slot 47 85880) 827)) = some (.pointer groups (some n),cur) := by
    change (if n ≤ n then some (Datum.pointer groups (some n),cur) else none) = _
    rw [ite_eq_left (Nat.le_refl n)]
  rw [borrowSlice,step,assign,evaluate,eq]
  rfl
def flag (k n : Nat) :=
  (HayateRustWordEval.apply (BitVec.ofNat 64 k) (BitVec.ofNat 64 n) .lt).toNat

def measured (after : Heap) (a b groups : Address) (len x y k n : Nat) :=
  let m := copied after a b len x y k
  let ptr := Datum.pointer (located groups) (some n)
  let m' := replace (replace m (.localSlot 47) ptr) (.localSlot 10) ptr
  replace (replace m' (.localSlot 11) (.bits n)) (.localSlot 12) (.bits (flag k n))

theorem first (base : Mirror mem host) (next : Mirror host after)
    (field : (Address.field a (.adt 1108 none) 2).load mem =
      some (.pointer groups (some n))) :
    firstBlock.body.foldlM step (enter tableWorker.id after (values a b len x y k)) =
      some (measured after a b groups len x y k n) := by
  change (step (copied after a b len x y k) receive).bind _ = _
  rw [field_step (reading base next field)]
  change (step (replace (copied after a b len x y k) (.localSlot 47)
    (.pointer (located groups) (some n))) borrowSlice).bind _ = _
  rw [borrow_step]
  rfl

theorem flag_lt (eq : flag k n = 1) : k % 2^64 < n % 2^64 := by
  have : (BitVec.ofNat 64 k).toNat < (BitVec.ofNat 64 n).toNat := by
    apply Decidable.byContradiction
    intro ge
    simp only [flag,HayateRustWordEval.apply,decide_eq_false ge] at eq
    contradiction
  exact this
/-- The Rust assertion uses a 64-bit comparison even when the
    incoming raw slice metadata has an arbitrary natural length. -/
theorem less (base : Mirror mem host) (next : Mirror host after)
    (field : (Address.field a (.adt 1108 none) 2).load mem =
      some (.pointer groups (some n)))
    (frame : Frame lib cleanup fuel depth tableWorker.id s after
      (values a b len x y k) last ans t) :
    k % 2^64 < n % 2^64 := by
  have ran := frame.executed
  obtain _|gas := fuel
  · contradiction
  obtain ⟨bb,r,hit,step₀,_⟩ := HayateRustUllbcDriver.split ran
  have pos : source tableWorker.id 0 = some firstBlock := rfl
  cases pos.symm.trans hit
  obtain ⟨cur,result,body,called,exit⟩ := completed step₀
  rw [first base next field] at body
  cases body
  change some (_,s,(none : Option Receipt)) = some (result,r.state,r.receipt) at called
  rw [← (Prod.mk.inj (Option.some.inj called)).1] at exit
  have term : firstBlock.exit = .check (.move (.slot 12 2098)) true
      (.bounds (.move (.slot 11 827)) (.copy (.slot 9 827))) 2 1 := rfl
  rw [term] at exit
  have yes := read_slot (d := 12) rfl (asserted exit).2
  exact flag_lt (Datum.bits.inj yes)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGroupSlice
