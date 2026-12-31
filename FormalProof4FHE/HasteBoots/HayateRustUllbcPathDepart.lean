module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathReflect

@[expose] public section
/-!
# Preserve live words across control transfers of the Merkle verifier
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathDepart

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

open HayateRustUllbcPathBits (Earlier unchanged plain taken flushed assigned)
open HayateRustUllbcPathPositions (checked on)
open HayateRustUllbcCapture (collect)
open HayateRustUllbcBranchReads (Agrees)
open HayateRustUllbcExit (readBits)
variable {reg' : Register} {last : Heap} {log : List HayateRustUllbcCapture.Write} {a b ty : Nat}
    {flag : Bool} {test : Operand}

theorem guards (live : exitOK bb = true) (values : Matches (finish bb) last reg)
    (fresh : ∀ d ∈ finish bb, tested d = true → reg d = reg' d) :
    Agrees method (beforeExit method bb last) reg' reg' bb.exit := by
  have prior := values.earlier (flushed method bb)
  unfold exitOK at live
  generalize e : bb.exit = term at live ⊢
  cases term <;> try trivial
  case ret => intro h; contradiction
  all_goals
    intro d n direct got
    simp only [direct,Option.any_some,Bool.and_eq_true,List.contains_iff_mem] at live
    exact (fresh d live.2.2 live.2.1).symm.trans (prior d live.2.2 n got)

theorem control (allow : plain test = true) (go : readBits mem test = some (n,out)) :
    Earlier mem out := by
  obtain ⟨_,_,_,used⟩ := HayateRustUllbcExit.bits go
  exact taken allow used

/-- Only block 79 crosses a destructor with live scalar state.
    The three instructions before the drop update other slots. -/
theorem before_drop
    (run : collect svc (phases method (raw 79)) mem = some (log,last))
    (used : d ∈ finish (raw 79)) : last (.localSlot d) = mem (.localSlot d) := by
  let m := replace (replace (clear mem [141,140,139]) (.localSlot 143) .vacant)
    (.localSlot 162) (.bits 0)
  let move := Step.assign (.slot 143 74827) (.use (.move (.slot 67 74827)) true)
  have full : (phases method (raw 79)).foldlM (tick svc) mem = some last := by
    rw [← HayateRustUllbcCapture.result,run]
    rfl
  have final₀ : step m move = some last := by
    let p0 : Phase := ⟨[141,140,139],.localStep (.live 143)⟩
    let p1 : Phase := ⟨[],.localStep (.assign (.slot 162 2098)
      (.use (.lit (.bool false) 2098) true))⟩
    let p2 : Phase := ⟨[],.localStep move⟩
    have plan : phases method (raw 79) = [p0,p1,p2] := rfl
    have begin₀ : tick svc mem p0 = some (replace (clear mem [141,140,139])
      (.localSlot 143) .vacant) := rfl
    have next : tick svc (replace (clear mem [141,140,139]) (.localSlot 143) .vacant) p1 =
        some m := rfl
    simp only [plan,List.foldlM_cons,begin₀,next,Option.bind_eq_bind,Option.bind_some,
      List.foldlM_nil] at full
    cases e : step m move with
    | none => rw [show tick svc m p2 = none from e] at full; contradiction
    | some u => rw [show tick svc m p2 = some u from e] at full; exact full
  obtain ⟨v,after,w,read,_,rfl⟩ := assigned
    (show assign m (.slot 143 74827) (.use (.move (.slot 67 74827)) true) = _ from final₀)
  change take m (.move (.slot 67 74827)) = _ at read
  rw [take] at read
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp read
  cases more
  change d ∈ [2,59,60] at used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl|rfl|rfl <;> rfl

theorem drop_live (hit : source method bb.number = some bb)
    (facts : Facts bb.number mem out) (run : collect svc (phases method bb) mem = some (log,last))
    (loc : bb.number = 79) (used : d ∈ finish bb) :
    last (.localSlot d) = out (.localSlot d) := by
  rw [loc] at hit facts
  have eq : source method 79 = some (raw 79) := rfl
  cases eq.symm.trans hit
  exact (before_drop run used).trans (facts d used).symm

theorem preserved (hit : source method bb.number = some bb)
    (facts : Facts bb.number mem out) (run : collect svc (phases method bb) mem = some (log,last))
    (go : leave cleanup flag (beforeExit method bb last) bb.exit = some (pc,out))
    (used : d ∈ finish bb) (stored : out (.localSlot d) = .bits n) :
    last (.localSlot d) = .bits n := by
  have live := (checked hit (on facts)).2.2.1
  unfold exitOK at live
  generalize e : bb.exit = term at live go
  cases term <;> try contradiction
  case drop =>
    simp only [Bool.or_eq_true,beq_iff_eq,List.isEmpty_iff] at live
    rcases live with loc|empty
    · exact (drop_live hit facts run loc used).trans stored
    rw [empty] at used
    contradiction
  all_goals
    apply flushed method bb d n
    first
    | cases go; exact stored
    | exact control (Bool.and_eq_true_iff.mp live).1
        (HayateRustUllbcExit.asserted go).2 d n stored
    | rcases HayateRustUllbcExit.branch go with ⟨yes,_⟩|⟨yes,_⟩ <;>
        exact control (Bool.and_eq_true_iff.mp live).1 yes d n stored
    | rw [leave] at go
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp go
      cases eq
      exact stored

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathDepart
