module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathSites

@[expose] public section
/-!
# Eliminate impossible sites and recover live registers at a block boundary
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathPositions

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

open HayateRustUllbcLength (targets destination)
open HayateRustUllbcPathSites (checked_sites)

theorem on (facts : Facts j mem post) : active j = true := by
  unfold active
  by_cases a : j = 3
  · subst j; contradiction
  by_cases b : j = 29
  · subst j; contradiction
  by_cases c : j = 78
  · subst j; contradiction
  simp [a,b,c]

theorem contained {xs ys : List Nat} (sub : subset xs ys = true) (mem₀ : d ∈ xs) : d ∈ ys :=
  List.contains_iff_mem.mp (List.all_eq_true.mp sub _ mem₀)

theorem checked (hit : source method bb.number = some bb)
    (live : active bb.number = true) :
    (∀ ref, siteHooks method bb.number ≠ .trailer ref) ∧
    (∀ d ∈ need bb 0, d ∈ start (some bb.number)) ∧
    exitOK bb = true ∧
    (∀ pc ∈ targets bb.exit, ∀ d ∈ start pc, d ∈ finish bb) ∧
    sites bb = true := by
  have ok := List.all_eq_true.mp checked_sites bb (source_mem hit)
  simp only [valid,live,Bool.not_true,Bool.false_or,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := ok
  refine ⟨?_,fun _ => contained b,c,fun _ target _ =>
    contained (List.all_eq_true.mp d _ target),e⟩
  intro ref eq
  rw [eq] at a
  contradiction

theorem at_site (hit : source method bb.number = some bb)
    (live : active bb.number = true) (pos : (instructions method bb)[k]? = some instr)
    (phase : (phases method bb)[k]? = some ph) : siteOK bb k ph instr = true := by
  have ok := (checked hit live).2.2.2.2
  have line := List.all_eq_true.mp ok k
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp pos).choose)
  rw [pos,phase] at line
  exact line

theorem at_put (got : siteOK bb k ph (.put d o) = true) :
    (∀ e ∈ need bb (k+1), e ≠ d → e ∈ need bb k) ∧
    putOK bb k d o ph.action = true ∧
    (o = .any ∨ (∃ x, o = .read x ∧ tested d = false)) := by
  unfold siteOK at got
  simp only [Bool.and_eq_true] at got
  obtain ⟨⟨sub,valid₀⟩,dest⟩ := got
  refine ⟨fun e used diff => contained sub
    (List.mem_filter.mpr ⟨used,bne_iff_ne.mpr diff⟩),valid₀,?_⟩
  cases o with
  | any => exact .inl rfl
  | read r =>
    simp only [Bool.not_eq_true'] at dest
    exact .inr ⟨r,rfl,dest⟩
  | tag => contradiction

theorem at_visit (got : siteOK bb k ph (.visit ref) = true) :
    (∀ d ∈ need bb (k+1), d ∈ need bb k) ∧
      ((bb.number = 103 ∧ k = 16 ∧ ref = parent ∧ ∃ inv, ph.action = .inspect inv) ∨
       (bb.number = 67 ∧ k = 0 ∧ ref = marker ∧ ph.action = .emit)) := by
  rw [siteOK,Bool.and_eq_true] at got
  obtain ⟨sub,got⟩ := got
  refine ⟨fun _ => contained sub,?_⟩
  cases e : ph.action <;> rw [e] at got <;> try contradiction
  all_goals
    rw [decide_eq_true_eq] at got
    obtain ⟨loc,rfl,a,b,c⟩ := got
    cases ref
    simp only at a b c
    subst_vars
  · exact .inl ⟨loc,rfl,rfl,_,rfl⟩
  exact .inr ⟨loc,rfl,rfl,rfl⟩

theorem gone (vanish : kind bb k d o = .gone) : d ∉ need bb (k+1) := by
  intro used
  unfold kind at vanish
  rw [ite_eq_left (List.contains_iff_mem.mpr used)] at vanish
  cases o <;> simp only at vanish <;> try contradiction
  all_goals
    split at vanish <;> try contradiction
    split at vanish <;> contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathPositions
