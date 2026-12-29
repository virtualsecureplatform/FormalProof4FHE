module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTableGroups

@[expose] public section
/-!
# Check both table dispatch functions and the tag required at their returns
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUnitSites

open HayateRustSource
open HayateRustMir (Instruction SiteRef)
open HayateRustCalls (Call Model Value)
open HayateRustLocals (Term)
open HayateRustCells (Bank Cell compute)
open HayateRustFrozen (initial assign calculate)
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcPhases (instructions)
open HayateRustUllbcTableInput (lengthBlock rangeBlock batchBlock endBlock)
open HayateRustUllbcTableSize (cases_table)
open HayateRustUllbcHeap (Heap)
open HayateRustUllbcDriver (Handler Next block)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcTableBank (origin atOp groups closure next_bank stored)
open HayateRustUllbcTableState (early)
open HayateRustUllbcReplay (completed)
open HayateRustMir (Poll)
open HayateRustUllbcProjection (Hook)
open HayateRustUllbcTableSize (at_batch)
open HayateRustMarshal (Powers store)
open HayateRustReturnValues (source prepare target privateInput)
open HayateRustIsolation (detached)
open HayateRustUllbcCallbackFrame (invokeBlock returnBlock)
open HayateRustUllbcPhases (phases Phase)
open HayateRustUllbcExit (leave checked)
open HayateRustUllbcBranchReads (Agrees return_tag)
open HayateRustMir (Register)
open HayateRustUllbcTableState (noTrailer)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {m : Model α} {a : Call α} {b : Bank α} {bb : BasicBlock}
    {i k n : Nat} {op : Instruction} {e : Term} {prev : Value α} {pc : Option Nat}
    {h : Handler S} {cleanup : Dispose} {mem : Heap} {s : S} {r : Next S}
variable {job ref : SiteRef} {how : Poll} {d : Nat}
variable {free : Call α} {pow : Powers α}
variable {j : Nat} {q : Phase} {rhs : HayateRustMir.Rhs} {out : Heap} {reg : Register}
def Selected (i : Nat) := i = tablePaths.id ∨ i = tableCallback.id

abbrev Ready (i j k : Nat) :=
  (i = tablePaths.id ∧ (j = 6 ∨ (j = 4 ∧ 11 ≤ k))) ∨
  (i = tableCallback.id ∧ (j = 2 ∨ (j = 0 ∧ 22 ≤ k)))

local instance : DecidableEq SiteRef := by
  intro x y
  rcases x with ⟨l,f,n⟩
  rcases y with ⟨l',f',n'⟩
  exact decidable_of_iff (l = l' ∧ f = f' ∧ n = n')
    ⟨by rintro ⟨rfl,rfl,rfl⟩; rfl,SiteRef.mk.inj⟩

def test (i j k : Nat) : Instruction → Bool
  | .put .. => decide (¬ Ready i j (k+1))
  | .unwrap _ => false
  | .visit ref =>
    if i = tablePaths.id ∧ j = 6 then decide (ref = ⟨2,0,12⟩ ∧ k = 0)
    else if i = tableCallback.id ∧ j = 2 then decide (ref = ⟨2,0,4⟩ ∧ k = 0)
    else false
  | .invoke ref d .result none =>
    if i = tableCallback.id ∧ j = 0 then decide (ref = ⟨1,0,0⟩ ∧ d = 0 ∧ k = 21)
    else false
  | .invoke _ d .result (some _) => decide (d = 0)
  | _ => false
def valid (i : Nat) (b : BasicBlock) :=
  noTrailer (siteHooks i b.number) &&
    (List.range (instructions i b).length).all fun k =>
      ((instructions i b)[k]?).all (test i b.number k)

theorem verified :
    (sourceBody tablePaths.id).blocks.all (valid tablePaths.id) = true ∧
    (sourceBody tableCallback.id).blocks.all (valid tableCallback.id) = true := by
  decide +kernel

theorem local_step (sel : Selected i) (hit : bb ∈ (sourceBody i).blocks)
    (pos : (instructions i bb)[k]? = some op) : test i bb.number k op = true := by
  have all : (sourceBody i).blocks.all (valid i) = true := by
    rcases sel with rfl|rfl
    · exact verified.1
    · exact verified.2
  have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all bb hit)).2
  have at₀ := List.all_eq_true.mp ok k
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp pos).choose)
  rw [pos] at at₀
  exact at₀

theorem no_trailer (sel : Selected i) (hit : bb ∈ (sourceBody i).blocks)
    (here : siteHooks i bb.number = .trailer ref) : False := by
  have all : (sourceBody i).blocks.all (valid i) = true := by
    rcases sel with rfl|rfl
    · exact verified.1
    · exact verified.2
  have test₀ := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all bb hit)).1
  rw [here] at test₀
  contradiction
theorem callback_blocks (hit : bb ∈ (sourceBody tableCallback.id).blocks) :
    bb = invokeBlock ∨ bb = returnBlock := by
  change bb ∈ [invokeBlock,returnBlock] at hit
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using hit

theorem put (sel : Selected i) (hit : bb ∈ (sourceBody i).blocks)
    (pos : (instructions i bb)[k]? = some (.put d rhs)) :
    ¬ Ready i bb.number (k+1) :=
  of_decide_eq_true (local_step sel hit pos)

theorem visit (sel : Selected i) (hit : bb ∈ (sourceBody i).blocks)
    (pos : (instructions i bb)[k]? = some (.visit ref)) :
    (i = tablePaths.id ∧ bb = endBlock ∧ ref = ⟨2,0,12⟩ ∧ k = 0) ∨
    (i = tableCallback.id ∧ bb = returnBlock ∧ ref = ⟨2,0,4⟩ ∧ k = 0) := by
  have test₀ := local_step sel hit pos
  rcases sel with rfl|rfl
  · rcases cases_table hit with rfl|rfl|rfl|rfl
    all_goals try contradiction
    left
    exact ⟨rfl,rfl,of_decide_eq_true test₀⟩
  rcases callback_blocks hit with rfl|rfl
  · contradiction
  right
  exact ⟨rfl,rfl,of_decide_eq_true test₀⟩

theorem poll (sel : Selected i) (hit : bb ∈ (sourceBody i).blocks)
    (pos : (instructions i bb)[k]? = some (.invoke ref d how none)) :
    i = tableCallback.id ∧ bb = invokeBlock ∧ ref = ⟨1,0,0⟩ ∧ d = 0 ∧ how = .result ∧ k = 21 := by
  have test₀ := local_step sel hit pos
  rcases sel with rfl|rfl
  · cases how <;> contradiction
  rcases callback_blocks hit with rfl|rfl
  · cases how <;> try contradiction
    obtain ⟨ref₀,d₀,k₀⟩ := of_decide_eq_true
      (show decide (ref = ⟨1,0,0⟩ ∧ d = 0 ∧ k = 21) = true from test₀)
    exact ⟨rfl,rfl,ref₀,d₀,rfl,k₀⟩
  · cases how <;> contradiction
theorem parallel (sel : Selected i) (hit : bb ∈ (sourceBody i).blocks)
    (pos : (instructions i bb)[k]? = some (.invoke ref d how (some job))) :
    d = 0 ∧ how = .result := by
  have test₀ := local_step sel hit pos
  cases how <;> try contradiction
  exact ⟨of_decide_eq_true test₀,rfl⟩

theorem result_hook (sel : Selected i) (hit : bb ∈ (sourceBody i).blocks)
    (pos : (instructions i bb)[k]? = some (.visit ref))
    (ph : (phases i bb)[k]? = some q) :
    target i ref = .foreign "mir::return" ∧ q.action = .emit ∧ Ready i bb.number k := by
  rcases visit sel hit pos with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    exact ⟨rfl,Option.some.inj (congrArg (Option.map Phase.action) ph.symm),by decide +kernel⟩

theorem separate (sel : Selected i) : tags i 0 = .separate := by
  rcases sel with rfl|rfl <;> rfl

def Produced (i : Nat) (bb : BasicBlock) (r : Register) :=
  Ready i bb.number (instructions i bb).length → r 0 = 0

theorem registers_ok (sel : Selected i) (hit : bb ∈ (sourceBody i).blocks)
    (ran : leave cleanup (checked i) mem bb.exit = some (pc,out))
    (ok : Produced i bb reg) (b : Bank α) :
    Agrees i mem reg (HayateRustRegisterView.registers (tags i) b reg) bb.exit := by
  have ret : bb.exit = .ret → Ready i bb.number (instructions i bb).length := by
    rcases sel with rfl|rfl
    · rcases cases_table hit with rfl|rfl|rfl|rfl <;> intro eq <;> first | contradiction | decide +kernel
    rcases callback_blocks hit with rfl|rfl <;> intro eq <;> first | contradiction | decide +kernel
  have simple : bb.exit = .ret ∨ ∃ inv j unwind, bb.exit = .call inv j unwind := by
    rcases sel with rfl|rfl
    · rcases cases_table hit with rfl|rfl|rfl|rfl <;> first | exact .inl rfl | exact .inr ⟨_,_,_,rfl⟩
    rcases callback_blocks hit with rfl|rfl <;> first | exact .inl rfl | exact .inr ⟨_,_,_,rfl⟩
  rcases simple with eq|⟨_,_,_,eq⟩
  · rw [eq] at ran ⊢
    intro check n value
    rw [check] at ran
    cases Option.some.inj (value.symm.trans (return_tag ran))
    rw [HayateRustRegisterView.registers,separate sel]
    exact ok (ret eq)
  rw [eq]
  trivial
theorem carried (sel : Selected i) (hit : bb ∈ (sourceBody i).blocks)
    (ran : block h cleanup i bb mem s = some r) (next : r.pc = some n)
    (ready : Ready i n 0) (ok : Produced i bb reg) : reg 0 = 0 := by
  obtain ⟨_,after,_,_,exit⟩ := completed ran
  have off : bb.exit = .ret → False := by
    intro eq
    rw [eq,leave] at exit
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp exit
    cases ((Prod.mk.inj (Option.some.inj done)).1.trans next)
  apply ok
  rcases sel with rfl|rfl
  · rcases cases_table hit with rfl|rfl|rfl|rfl
    · have eq : some 2 = some n := (Prod.mk.inj (Option.some.inj exit)).1.trans next
      cases eq
      exact ((by decide +kernel : ¬ Ready tablePaths.id 2 0) ready).elim
    · have eq : some 4 = some n := (Prod.mk.inj (Option.some.inj exit)).1.trans next
      cases eq
      exact ((by decide +kernel : ¬ Ready tablePaths.id 4 0) ready).elim
    · decide +kernel
    exact (off rfl).elim
  rcases callback_blocks hit with rfl|rfl
  · decide +kernel
  exact (off rfl).elim

theorem no_entry (sel : Selected i) (hit : bb ∈ (sourceBody i).blocks)
    (ran : block h cleanup i bb mem s = some r) : r.pc ≠ some 0 := by
  intro eq
  obtain ⟨_,after,_,_,exit⟩ := completed ran
  rw [eq] at exit
  have off : bb.exit = .ret → False := by
    intro ret
    rw [ret,leave] at exit
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp exit
    cases (Prod.mk.inj (Option.some.inj done)).1
  rcases sel with rfl|rfl
  · rcases cases_table hit with rfl|rfl|rfl|rfl <;> first | exact off rfl | cases (Prod.mk.inj (Option.some.inj exit)).1
  rcases callback_blocks hit with rfl|rfl <;> first | exact off rfl | cases (Prod.mk.inj (Option.some.inj exit)).1
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUnitSites
