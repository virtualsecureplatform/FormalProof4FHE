module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcReadOnlyCalls

@[expose] public section
/-!
# Check how table_hashes carries its digest vector around the loop
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafSlots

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
abbrev method := tableLeaves.id

def start := tableLeaves.ullbc.blocks[7]'(by decide +kernel)
def pack := tableLeaves.ullbc.blocks[14]'(by decide +kernel)
def borrow := tableLeaves.ullbc.blocks[20]'(by decide +kernel)
def compute := tableLeaves.ullbc.blocks[26]'(by decide +kernel)
def append := tableLeaves.ullbc.blocks[27]'(by decide +kernel)

/-- Slots 19, 43 and 44 carry respectively the accumulator, a
    two-phase borrow of it, and a fresh digest from the child. -/
def live (pc : Option Nat) :=
  pc.any fun n => [15,17,20,23,25,26,28,30,31,33,36,38,40,41,42].contains n

def held (pc : Option Nat) :=
  pc.any fun n => [36,38,40,41].contains n

def fresh (pc : Option Nat) := pc == some 41

def packed (pc : Option Nat) :=
  pc.all fun n => [13,29,35,37,39].contains n

def unchanged (d : Nat) (b : BasicBlock) :=
  intact d b && HayateRustUllbcReadOnlyCalls.check method b

def transfer (b : BasicBlock) (pc : Option Nat) :=
  let j := b.number
  let src := some j
  (!live pc || j == 11 || (live src && (j == 41 || unchanged 19 b))) &&
  (!held pc || j == 33 || (held src && unchanged 43 b)) &&
  (!fresh pc || j == 40) &&
  (!packed pc || j == 26 || need method j == .never || (packed src && unchanged 0 b))

def check (b : BasicBlock) := (targets b.exit).all (transfer b)

theorem verified : (sourceBody method).blocks.all check = true := by decide +kernel

theorem top : method < count := by decide +kernel

def handlerFor (eval : Eval) (p : Local) (orders : Order S) (read : Read) (env : Handler S)
    (cleanup : Dispose) (fuel depth : Nat) : Handler S :=
  handler (library (helpers eval p) orders read env) cleanup fuel depth

abbrev Run (eval : Eval) (p : Local) (orders : Order S) (read : Read) (env : Handler S)
    (cleanup : Dispose) (fuel depth : Nat) :=
  block (handlerFor eval p orders read env cleanup fuel depth) cleanup method

def vector (ds : List Output) : Datum := .vector (ds.map digest)
def result (ds : List Output) : Datum := .data 326 (some 0) [vector ds]

def each (read : Read) (ds : List Output) : Prop := ∀ z ∈ ds, ∃ msg, z = read .shake msg

def Accumulator (read : Read) (v : Datum) :=
  ∃ ds, v = vector ds ∧ ds.length < 2^64 ∧ each read ds

def OutputSlot (read : Read) (v : Datum) :=
  ∃ ds, v = result ds ∧ ds.length < 2^64 ∧ each read ds

def owner := Address.root (.localSlot 19)
def ticket := Datum.pointer owner none

structure Holds (read : Read) (pc : Option Nat) (mem : Heap) : Prop where
  active : live pc = true → Accumulator read (mem (.localSlot 19))
  alias : held pc = true → mem (.localSlot 43) = ticket
  child : fresh pc = true → Produced read (mem (.localSlot 44))
  returned : packed pc = true → OutputSlot read (mem (.localSlot 0))
theorem transition (hit : source method j = some bb)
    (ran : block h cleanup method bb mem s = some r) :
    (live r.pc = true → bb = start ∨
      live (some j) = true ∧ (bb = append ∨ unchanged 19 bb = true)) ∧
    (held r.pc = true → bb = borrow ∨ held (some j) = true ∧ unchanged 43 bb = true) ∧
    (fresh r.pc = true → bb = compute) ∧
    (packed r.pc = true → bb = pack ∨ need method j = .never ∨
      packed (some j) = true ∧ unchanged 0 bb = true) := by
  obtain ⟨_,_,_,_,exit⟩ := completed ran
  have ok := List.all_eq_true.mp (List.all_eq_true.mp verified bb (source_mem hit))
    r.pc (destination exit)
  simp only [transfer,source_number hit,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    beq_iff_eq] at ok
  have unique {b} (e : source method j = some b) := (Option.some.inj (hit.symm.trans e))
  obtain ⟨⟨⟨active,alias⟩,child⟩,returned⟩ := ok
  refine ⟨fun eq => ?_,fun eq => ?_,fun eq => ?_,fun eq => ?_⟩
  · rw [eq] at active
    rcases active with ((off|rfl)|⟨prev,rfl|same⟩)
    · contradiction
    · exact .inl (unique rfl)
    · exact .inr ⟨prev,.inl (unique rfl)⟩
    exact .inr ⟨prev,.inr same⟩
  · rw [eq] at alias
    rcases alias with (off|rfl)|stay
    · contradiction
    · exact .inl (unique rfl)
    exact .inr stay
  · rw [eq] at child
    rcases child with off|rfl
    · contradiction
    exact unique rfl
  rw [eq] at returned
  rcases returned with ((off|rfl)|bad)|stay
  · contradiction
  · exact .inl (unique rfl)
  · exact .inr (.inl bad)
  exact .inr (.inr stay)

theorem stable (safe : SafeDrop cleanup) (quiet : Quiet eval)
    (hit : source method j = some bb) (same : unchanged d bb = true)
    (ran : Run eval p orders read env cleanup fuel depth bb mem s = some r) :
    r.heap (.localSlot d) = mem (.localSlot d) :=
  keeps safe quiet top (source_mem hit) (Bool.and_eq_true_iff.mp same).1
    (Bool.and_eq_true_iff.mp same).2 ran

theorem initial (read : Read) (mem : Heap) : Holds read (some 0) mem := by
  constructor <;> intro eq <;> contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafSlots
