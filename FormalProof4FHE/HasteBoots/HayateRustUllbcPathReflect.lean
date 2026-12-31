module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathObserved

@[expose] public section
/-!
# Derive each live scalar from a phase of the successful raw execution
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathReflect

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
open HayateRustUllbcReceipt (atState)
open HayateRustUllbcFixedCalls (site)
open HayateRustUllbcFixedServices (Codec)
open HayateRustUllbcTableServices (Eval)
open HayateRustUllbcHashState (Read)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcPathWalk (PathRun)
variable {codec : Codec} {eval : Eval} {p : Local} {orders : Order S} {read : Read}
    {env : Handler S} {fuel depth : Nat} {req : Request} {ans : Reply}
local notation "run₀" => PathRun codec eval p orders read env cleanup fuel depth

open HayateRustUllbcPathBits (Earlier unchanged erased cleared assigned evaluated)
open HayateRustUllbcPathInvoke (Keeps put during)
open HayateRustUllbcPathScalar (regular direct value_eq)
open HayateRustUllbcPathPositions (at_put)
open HayateRustUllbcPathObserved (uncast observed empty_value)
open HayateRustUllbcCapture (collect)
variable {base last : Heap} {log : List HayateRustUllbcCapture.Write} {mode : Kind}

def Reflects (reg : Register) (post : Heap) (d : Nat) : Kind → Prop
  | .gone => True
  | .copy e => ∀ n, post (.localSlot d) = .bits n → reg e = n
  | .compute e => post (.localSlot d) = .bits (HayateRustWordEval.eval reg e)
  | .input => ∃ n, post (.localSlot d) = .bits n
  | .empty => post (.localSlot d) = .bits 0

theorem assigned_value (state : Matches (need bb k) mem reg)
    (shape : resultOK bb k d t rhs mode = true)
    (read : evaluate mem rhs = some (v,after)) (cast : ascribe t rhs v = some w)
    (copy : recorded bb.number k d = true → ∃ n, w = .bits n) :
    Reflects reg (replace after (.localSlot d) w) d mode := by
  cases mode <;> rw [resultOK] at shape <;>
    simp only [Reflects,HayateRustUllbcStore.root_eq]
  case copy e =>
    simp only [Bool.and_eq_true,List.contains_iff_mem] at shape
    obtain ⟨⟨normal,src⟩,used⟩ := shape
    unfold readFrom at src
    split at src <;> try contradiction
    rw [beq_iff_eq] at src
    intro n eq
    apply state e used
    exact (direct src read).trans ((uncast normal cast).symm.trans eq)
  case compute e =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at shape
    exact value_eq state shape.2 shape.1.2 shape.1.1 read cast
  case input =>
    rw [Bool.or_eq_true,Bool.and_eq_true] at shape
    rcases shape with ⟨normal,len⟩|rec₀
    · exact HayateRustUllbcPathObserved.length normal len read cast
    exact copy rec₀
  case empty => contradiction

theorem locally (state : Matches (need bb k) mem reg)
    (ok : putOK bb k d o (.localStep st) = true)
    (ran : step mem st = some post)
    (copy : recorded bb.number k d = true → ∃ n, post (.localSlot d) = .bits n) :
    Keeps d mem post ∧ Reflects reg post d (kind bb k d o) := by
  unfold putOK at ok
  split at ok
  · rename_i r a
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨rfl,value⟩ := ok
    cases a
    cases ran
    rw [value]
    exact ⟨put unchanged _,trivial⟩
  · rename_i r t v a
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨rfl,allowed⟩,valid₀⟩ := ok
    cases a
    obtain ⟨_,_,_,read,cast,rfl⟩ := assigned ran
    simp only [HayateRustUllbcStore.root_eq] at copy
    exact ⟨put (evaluated allowed read) _,assigned_value state valid₀ read cast copy⟩
  all_goals contradiction

theorem step_values
    (hit : source method bb.number = some bb)
    (facts : Facts bb.number base out)
    (pos : (instructions method bb)[k]? = some (.put d o))
    (loc : (phases method bb)[k]? = some ph)
    (prior : ((phases method bb).take k).foldlM (tick svc) base = some mem)
    (ran : tick svc mem ph = some post)
    (tail : collect svc ((phases method bb).drop (k+1)) post = some (log,last))
    (go : leave cleanup (HayateRustUllbcExit.checked method) (beforeExit method bb last)
      bb.exit = some (pc,out))
    (service : svc = atState run₀ method bb.number s)
    (state : Matches (need bb k) mem reg) :
    Keeps d mem post ∧ Reflects reg post d (kind bb k d o) := by
  have here := HayateRustUllbcPathPositions.at_site hit
    (HayateRustUllbcPathPositions.on facts) pos loc
  have ok := (at_put here).2.1
  cases e : ph.action <;> rw [e] at ok <;> try contradiction
  case localStep st =>
    have copy := fun (c : recorded bb.number k d = true) =>
      observed hit facts c loc prior ran
    rw [tick,e,act] at ran
    obtain ⟨keep,done⟩ := locally (state.earlier (cleared ph.dead)) ok ran copy
    exact ⟨fun q diff n val => cleared ph.dead q n (keep q diff n val),done⟩
  case invoke inv =>
    rw [putOK,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨dst,calls⟩,valid₀⟩ := ok
    subst svc
    obtain ⟨keep,word⟩ := during hit loc e calls dst ran
    refine ⟨keep,?_⟩
    generalize kind bb k d o = cat at valid₀ ⊢
    cases cat <;> try contradiction
    · trivial
    · exact word valid₀
    rw [callOK,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at valid₀
    exact empty_value hit facts valid₀.1 valid₀.2 pos tail go

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathReflect
