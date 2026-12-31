module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathPositions
public import FormalProof4FHE.HasteBoots.HayateRustUllbcCapture

@[expose] public section
/-!
# Read all scalar inputs directly from the successful Rust block
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathObserved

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

open HayateRustUllbcPathBits (Earlier)
open HayateRustUllbcPathScalar (regular)
open HayateRustUllbcCapture (collect)
variable {flag : Bool} {base last : Heap} {log : List HayateRustUllbcCapture.Write}

theorem caught (facts : Facts j base out) (at₀ : recorded j k d = true) :
    Copied j k d base := by
  rw [recorded,decide_eq_true_eq] at at₀
  rcases at₀ with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩ <;> exact facts

theorem observed (hit : source method bb.number = some bb)
    (facts : Facts bb.number base out) (at₀ : recorded bb.number k d = true)
    (loc : (phases method bb)[k]? = some ph)
    (prior : ((phases method bb).take k).foldlM (tick svc) base = some mem)
    (ran : tick svc mem ph = some post) :
    ∃ n, post (.localSlot d) = .bits n := by
  apply caught facts at₀ svc
  rw [raw,hit,Option.getD_some]
  obtain ⟨lt,atPhase⟩ := List.getElem?_eq_some_iff.mp loc
  rw [List.take_succ_eq_append_getElem lt,atPhase,List.foldlM_append,prior]
  simp only [Option.bind_eq_bind,Option.bind_some,List.foldlM_cons,ran,List.foldlM_nil]
  rfl

theorem empty_value (hit : source method bb.number = some bb)
    (facts : Facts bb.number base out) (at₀ : bb.number = 2) (ix : k = 3)
    (pos : (instructions method bb)[k]? = some (.put d o))
    (tail : collect svc ((phases method bb).drop (k+1)) post = some (log,last))
    (go : leave cleanup (HayateRustUllbcExit.checked method) (beforeExit method bb last)
      bb.exit = some (pc,out)) : post (.localSlot d) = .bits 0 := by
  subst k
  rw [at₀] at hit facts
  have eq : source method 2 = some (raw 2) := rfl
  cases eq.symm.trans hit
  have here : (instructions method (raw 2))[3]? = some (.put 8 .any) := rfl
  cases here.symm.trans pos
  have done : (phases method (raw 2)).drop (3+1) = [] := rfl
  rw [done] at tail
  cases tail
  have memory : post = out := (Prod.mk.inj (Option.some.inj go)).2
  rw [memory]
  exact facts

theorem uncast (shape : regular t (.use x flag) = true) (next : ascribe t (.use x flag) v = some w) :
    w = v := by
  have eq : HayateRustSource.equivalentDecls x.ty t = none := by
    cases x with
    | lit l ty =>
      cases l <;> simp [regular] at shape <;> first | exact shape | exact shape.1
    | _ => simpa [regular] using shape
  rw [ascribe,eq] at next
  cases next
  rfl

theorem length (shape : regular t rhs = true) (len : fromLength rhs = true)
    (read : evaluate mem rhs = some (v,after)) (next : ascribe t rhs v = some w) :
    ∃ n, w = .bits n := by
  unfold fromLength at len
  split at len <;> try contradiction
  rw [uncast shape next]
  have got := original read
  rw [operand,HayateRustUllbcHeap.read,HayateRustUllbcHeap.address] at got
  obtain ⟨a,p,rest⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp p
  cases eq
  rw [Address.load] at rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨n,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨n,rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathObserved
