module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafReturns

@[expose] public section
/-!
# Check where the number of table digests tracks the query cursor
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafCount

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
def setup := tableLeaves.ullbc.blocks[10]'(by decide +kernel)
def measure := tableLeaves.ullbc.blocks[11]'(by decide +kernel)
def test := tableLeaves.ullbc.blocks[12]'(by decide +kernel)
def increment := tableLeaves.ullbc.blocks[28]'(by decide +kernel)

inductive Stage where
  | idle | seed | head | compare | filling | pushed | done
  deriving DecidableEq

def stage : Option Nat → Stage
  | some 15 | some 17 => .seed
  | some 20 => .head
  | some 23 => .compare
  | some 25 | some 28 | some 30 | some 31 | some 33 | some 36 | some 38
  | some 40 | some 41 => .filling
  | some 42 => .pushed
  | some 26 => .done
  | _ => .idle

def query (pc : Option Nat) := live pc || pc.any (fun j => [0,2,4,6,7,11].contains j)

def size (mem : Heap) := ((mem (.localSlot 19)).elements.getD []).length

theorem size_eq (got : mem (.localSlot 19) = vector ds) : size mem = ds.length := by
  simp only [size,got,vector,Datum.elements,Option.getD_some,List.length_map]

def Cursor (n : Nat) (pc : Option Nat) (mem : Heap) : Prop :=
  let k := size mem
  match stage pc with
  | .idle => True
  | .seed => k = 0
  | .head => mem (.localSlot 23) = .bits k ∧ k ≤ n % 2^64
  | .compare => mem (.localSlot 23) = .bits k ∧ k ≤ n % 2^64 ∧
      mem (.localSlot 25) = .bits k ∧ mem (.localSlot 26) = .bits n
  | .filling => mem (.localSlot 23) = .bits k ∧ k < n % 2^64
  | .pushed => ∃ idx, mem (.localSlot 23) = .bits idx ∧ k = idx+1 ∧ k ≤ n % 2^64
  | .done => k = n % 2^64

structure Counting (read : Read) (addr : Address) (n : Nat) (pc : Option Nat) (mem : Heap) :
    Prop where
  slots : Holds read pc mem
  src : query pc = true → mem (.localSlot 5) = .pointer addr (some n)
  count : Cursor n pc mem
  output : packed pc = true → ∃ ds, mem (.localSlot 0) = result ds ∧
    ds.length = n % 2^64 ∧ each read ds

def checkEdge (b : BasicBlock) (pc : Option Nat) :=
  let src := some b.number
  (!query pc || (query src && (b.number == 41 || unchanged 5 b))) &&
  (stage pc == .idle || [11,17,20,23,41,42].contains b.number ||
    ((stage pc == .seed || stage pc == .filling) && stage src == stage pc &&
      unchanged 19 b && unchanged 23 b))

def valid (b : BasicBlock) := (targets b.exit).all (checkEdge b)

theorem checked : (sourceBody method).blocks.all valid = true := by decide +kernel
theorem edge (hit : source method j = some bb)
    (ran : block h cleanup method bb mem s = some r) :
    (query r.pc = true → query (some j) = true ∧ (bb = append ∨ unchanged 5 bb = true)) ∧
    (stage r.pc = .idle ∨ bb = start ∨ bb = setup ∨ bb = measure ∨ bb = test ∨
      bb = append ∨ bb = increment ∨
      ((stage r.pc = .seed ∨ stage r.pc = .filling) ∧ stage (some j) = stage r.pc ∧
       unchanged 19 bb = true ∧ unchanged 23 bb = true)) := by
  obtain ⟨_,_,_,_,last⟩ := completed ran
  have ok := List.all_eq_true.mp (List.all_eq_true.mp checked bb (source_mem hit))
    r.pc (destination last)
  simp only [checkEdge,source_number hit,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    beq_iff_eq,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at ok
  have unique {b} (e : source method j = some b) := (Option.some.inj (hit.symm.trans e))
  obtain ⟨arg,cursor⟩ := ok
  constructor
  · intro need
    rw [need] at arg
    rcases arg with impossible|⟨before,rfl|keep⟩
    · contradiction
    · exact ⟨before,.inl (unique rfl)⟩
    exact ⟨before,.inr keep⟩
  rcases cursor with (idle|special)|⟨⟨⟨tag,same⟩,a⟩,b⟩
  · exact .inl idle
  · rcases special with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr (.inl (unique rfl))
    · exact .inr (.inr (.inl (unique rfl)))
    · exact .inr (.inr (.inr (.inl (unique rfl))))
    · exact .inr (.inr (.inr (.inr (.inl (unique rfl)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (unique rfl))))))
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (unique rfl)))))))
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨tag,same,a,b⟩))))))

theorem same_cursor (before : Cursor n (some j) mem)
    (tag : stage pc = .seed ∨ stage pc = .filling)
    (same : stage (some j) = stage pc)
    (v : out (.localSlot 19) = mem (.localSlot 19))
    (index : out (.localSlot 23) = mem (.localSlot 23)) : Cursor n pc out := by
  have count : size out = size mem := by rw [size,size,v]
  unfold Cursor at before ⊢
  rw [same] at before
  rcases tag with eq|eq
  · rw [eq] at before
    rw [eq,count]
    exact before
  rw [eq] at before
  rw [eq,count,index]
  exact before
theorem push_other (ran : Run eval p orders read env cleanup fuel depth append mem s = some r)
    (ptr : mem (.localSlot 43) = ticket)
    (sep : intact d append = true) (ne : d ≠ 19) :
    r.heap (.localSlot d) = mem (.localSlot d) := by
  have term : append.exit = .call pushCall 42 22 := rfl
  obtain ⟨cur,body₀,done⟩ := entered ran term
  obtain ⟨req,after,ans,changed,args,op,fx,wrote,_⟩ :=
    HayateRustUllbcVectors.executed top (source_mem (i := method) (j := 41) rfl)
      term (show HayateRustUllbcVectorSites.raw pushCall.func = some (706,.push) from rfl) done
  have params := (HayateRustUllbcLeafBorrow.pushing args).1
  rw [body (d := 43) (steps := append.body) (by decide +kernel) body₀,ptr] at params
  rw [params,ticket] at op fx
  obtain ⟨xs,_,_,_,rfl⟩ := HayateRustUllbcVectors.push_iff.mp op
  have other : changed (.localSlot d) = after (.localSlot d) := by
    apply HayateRustUllbcEffects.preserved fx
    intro c elem a dest
    cases List.mem_singleton.mp elem
    change some owner = some a at dest
    cases dest
    left
    intro eq
    exact ne (Root.localSlot.inj (Option.some.inj eq).symm)
  obtain ⟨b,off⟩ := Bool.and_eq_true_iff.mp sep
  change (arguments d pushCall && separate d pushCall.dest) = true at off
  obtain ⟨arg,dst⟩ := Bool.and_eq_true_iff.mp off
  rw [writing dst wrote,other,moved arg args,body (Bool.and_eq_true_iff.mp b).1 body₀]

theorem argument (safe : SafeDrop cleanup) (quiet : Quiet eval)
    (hit : source method j = some bb) (before : Counting read addr n (some j) mem)
    (ran : Run eval p orders read env cleanup fuel depth bb mem s = some r)
    (active : query r.pc = true) : r.heap (.localSlot 5) = .pointer addr (some n) := by
  obtain ⟨prior,rfl|stay⟩ := (edge hit ran).1 active
  · have eq : j = 41 := (source_number hit).symm
    subst j
    rw [push_other ran (before.slots.alias rfl) (d := 5) (by decide +kernel) (by decide)]
    exact before.src prior
  rw [stable safe quiet hit stay ran]
  exact before.src prior
theorem initialized (n : Nat)
    (ran : Run eval p orders read env cleanup fuel depth start mem s = some r) :
    Cursor n r.pc r.heap := by
  obtain ⟨_,_,_,_,last⟩ := completed ran
  have pc : r.pc = some 15 := (Prod.mk.inj (Option.some.inj last)).1.symm
  rw [pc]
  exact size_eq (empty ran)

theorem zero (safe : SafeDrop cleanup) (quiet : Quiet eval)
    (before : Cursor n (some 17) mem)
    (ran : Run eval p orders read env cleanup fuel depth setup mem s = some r) :
    Cursor n r.pc r.heap := by
  obtain ⟨cur,after,got,call,leave⟩ := completed ran
  have pc : r.pc = some 20 := (Prod.mk.inj (Option.some.inj leave)).1.symm
  have same : r.heap (.localSlot 19) = mem (.localSlot 19) :=
    stable safe quiet (j := 17) rfl (by decide +kernel) ran
  have eq : size r.heap = 0 := by rw [size,same]; exact before
  rw [pc]
  change r.heap (.localSlot 23) = .bits (size r.heap) ∧ size r.heap ≤ n % 2^64
  rw [eq,← (Prod.mk.inj (Option.some.inj leave)).2,
    ← (Prod.mk.inj (Option.some.inj call)).1]
  have fixed : cur = replace (replace (replace mem (.localSlot 58) (.bits 1))
      (.localSlot 23) .vacant) (.localSlot 23) (.bits 0) := (Option.some.inj got).symm
  rw [fixed]
  exact ⟨rfl,Nat.zero_le _⟩

theorem pushed (before : Counting read addr n (some 41) mem)
    (ran : Run eval p orders read env cleanup fuel depth append mem s = some r) :
    Cursor n r.pc r.heap := by
  obtain ⟨_,_,_,_,last⟩ := completed ran
  have pc : r.pc = some 42 := (Prod.mk.inj (Option.some.inj last)).1.symm
  have ptr := before.slots.alias rfl
  obtain ⟨ds,acc,_,_⟩ := before.slots.active rfl
  obtain ⟨msg,digest₀⟩ := before.slots.child rfl
  obtain ⟨eq,_⟩ := appended ran acc ptr digest₀
  have count : size r.heap = size mem + 1 := by
    rw [size_eq eq,size_eq acc,List.length_append,List.length_singleton]
  have old : mem (.localSlot 23) = .bits (size mem) ∧ size mem < n % 2^64 := before.count
  rw [pc]
  exact ⟨size mem,(push_other ran ptr (d := 23) (by decide +kernel) (by decide)).trans old.1,
    count,by rw [count]; exact old.2⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafCount
