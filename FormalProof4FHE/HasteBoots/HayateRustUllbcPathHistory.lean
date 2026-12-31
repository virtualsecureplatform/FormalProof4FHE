module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathLive

@[expose] public section
/-!
# Track the position of the private node call and the unique successful return
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathHistory

open HayateRustSource (sourceBody count siteHooks releaseLayout)
open HayateRustUllbc (BasicBlock End Invocation Step Place Operand Value BinOp)
open HayateRustUllbcHeap (Heap Datum Root Address operand)
open HayateRustUllbcMerkleEntry (method raw top)
open HayateRustUllbcStore (replace write store)
open HayateRustUllbcDriver (Handler Next Receipt block)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcCall (Request Reply Service prepare invoke)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcRvalue (step assign evaluate ascribe binary borrow calculate)
open HayateRustUllbcPhases (phases instructions Phase Action)
open HayateRustUllbcBlock (tick act beforeExit)
open HayateRustUllbcSchedule (clear schedule)
open HayateRustUllbcMove (take takeAll original)
open HayateRustUllbcPathWalk (Facts Copied Walk Recorded)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {mem after post out cur : Heap} {bb : BasicBlock} {term : End}
    {x y : Operand} {v w : Datum} {src : Place} {rhs : Value} {st : Step}
    {svc : Service} {ph : Phase} {i j k d t n : Nat} {xs : List Operand}
    {vs : List Datum} {inv : Invocation} {r : Next S} {pc : Option Nat}
    {cleanup : Dispose} {s : S} {h : Handler S}

open HayateRustUllbcPathSites (start need finish subset tested Kind kind resultOK putOK
  callOK readFrom recorded fromLength parent marker siteOK sites exitOK active valid)
open HayateRustUllbcPathScalar (Matches)
open HayateRustMir (Instruction Rhs SiteRef Register)
variable {o : Rhs} {instr : Instruction} {ref : SiteRef} {reg : Register}

open HayateRustUllbcPathPlan (Event)
open HayateRustUllbcPathWalk (Emits)
open HayateRustUllbcLength (targets)
variable {past here : List Event}

def seen (j k : Nat) := decide (j = 103 ∧ 16 < k)
def finished (j k : Nat) := decide (j = 67 ∧ 0 < k)

def eventsAt (past here : List Event) (j k : Nat) :=
  if seen j k then past ++ here else past

def stays (j k : Nat) : Instruction → Bool
  | .put d _ =>
    d != 3 && seen j k == seen j (k+1) && finished j k == finished j (k+1)
  | _ => true

def consistent (bb : BasicBlock) :=
  let ops := instructions method bb
  !active bb.number || (
    (bb.number != 103 || seen bb.number ops.length) &&
    (targets bb.exit).all (fun pc => finished bb.number ops.length == pc.isNone) &&
    (List.range ops.length).all fun k => ops[k]?.any (stays bb.number k))

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 68000 in
theorem verified : (sourceBody method).blocks.all consistent = true := by decide +kernel

theorem at_block (hit : source method bb.number = some bb) (live : active bb.number = true) :
    let ops := instructions method bb
    (bb.number = 103 → seen bb.number ops.length = true) ∧
    (∀ pc ∈ targets bb.exit, finished bb.number ops.length = pc.isNone) ∧
    ∀ k d o, ops[k]? = some (.put d o) →
      d ≠ 3 ∧ seen bb.number k = seen bb.number (k+1) ∧
        finished bb.number k = finished bb.number (k+1) := by
  have h := List.all_eq_true.mp verified bb (source_mem hit)
  simp only [consistent,live,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,
    bne_iff_ne] at h
  refine ⟨fun j => h.1.1.resolve_left (not_not.mpr j),fun _ dest =>
    beq_iff_eq.mp (List.all_eq_true.mp h.1.2 _ dest),?_⟩
  intro k d o pos
  have got := List.all_eq_true.mp h.2 k
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp pos).choose)
  simp only [pos,Option.any_some,stays,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at got
  exact ⟨got.1.1,got.1.2,got.2⟩

theorem start_prefix (j : Nat) (past here : List Event) :
    eventsAt past here j 0 = past ∧ finished j 0 = false := by
  simp [eventsAt,seen,finished]

theorem put (hit : source method bb.number = some bb) (live : active bb.number = true)
    (pos : (instructions method bb)[k]? = some (.put d o)) (past here : List Event) :
    d ≠ 3 ∧ eventsAt past here bb.number (k+1) = eventsAt past here bb.number k ∧
      finished bb.number (k+1) = finished bb.number k := by
  obtain ⟨keep,same,last⟩ := (at_block hit live).2.2 k d o pos
  exact ⟨keep,by rw [eventsAt,eventsAt,same],last.symm⟩

theorem end_prefix (hit : source method bb.number = some bb)
    (live : active bb.number = true) (go : pc ∈ targets bb.exit)
    (emits : Emits bb.number r here) (past : List Event) :
    let k := (instructions method bb).length
    eventsAt past here bb.number k = past ++ here ∧ finished bb.number k = pc.isNone := by
  obtain ⟨sent,done,_⟩ := at_block hit live
  refine ⟨?_,done pc go⟩
  by_cases loc : bb.number = 103
  · simp only [eventsAt,sent loc,ite_true]
  rw [Emits,ite_eq_right loc] at emits
  simp [eventsAt,emits]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathHistory
