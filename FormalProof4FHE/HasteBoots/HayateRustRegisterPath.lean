module
public import FormalProof4FHE.HasteBoots.HayateRustJumps
public import FormalProof4FHE.HasteBoots.HayateRustValueBlocks

@[expose] public section
/-!
# Normal execution without branch-test assumptions
-/
namespace FormalProof4FHE.HasteBoots.HayateRustRegisterPath

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustRun HayateRustOperands HayateRustDataFlow
open HayateRustAvailable (Log)
open HayateRustSnapshots HayateRustCells
open HayateRustFrozen
open HayateRustValueReads
open HayateRustSwitches
open HayateRustControlValues
open HayateRustJumps
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {a c : Call α} {m : Method}
    {p : HayateRustAssignments.Program} {pc dst bits n : Nat} {f : Locals}
    {j l : Journal α} {ref : SiteRef} {x y : S} {ts : Log α S} {invoke : Invoke α S}
variable {bank : Bank α} {slot : Option Nat} {returned : Value α} {w : Option Term}
    {op : Instruction} {bits' : Nat}
variable {r t : Register} {bb : Block} {dest : Destinations}
    {xs ys : Log α S} {ops : List Instruction}
variable {code : MethodCode} {k : Certificate} {tag : Option Producer}
    {old : Option Fact} {d i : Nat}
/-- Calls are observed at their instruction. The control register
    receives the actual tag at the instruction producing it. -/
inductive BlockRun (code : MethodCode) (p : HayateRustAssignments.Program) (m : Method)
    (model : Model α) (a : Call α) (invoke : Invoke α S) (bb : Block) :
    Nat → List Instruction → Register → Bank α → Value α → S → Log α S →
    Register → Bank α → S → Prop
  | nil (n u z prev x : _) : BlockRun code p m model a invoke bb n [] u z prev x [] u z x
  | more {op ops n u v w z z' prev x t y xs ys : _}
      (run : Step op u xs v)
      (now : Observe p m model a invoke z x xs t)
      (write : Capture model a op (code.write bb.number n) z
        (assign model a op (p.write bb.number n) z (direct prev xs op)) v)
      (rest : BlockRun code p m model a invoke bb (n+1) ops v
        (assign model a op (p.write bb.number n) z (direct prev xs op)) (result xs)
        t ys w z' y) :
      BlockRun code p m model a invoke bb n (op :: ops) u z prev x (xs ++ ys) w z' y

inductive Path (code : MethodCode) (p : HayateRustAssignments.Program) (m : Method)
    (model : Model α) (a : Call α) (invoke : Invoke α S) :
    Nat → Register → Bank α → S → Log α S → S → Prop
  | done (u z x : _) : Path code p m model a invoke 0 u z x [] x
  | enter {bb u v bank bank' x t z y dst xs ys zs : _}
      (atBlock : bb ∈ m.blocks)
      (run : BlockRun code p m model a invoke bb 0 bb.instructions u bank (.fields [])
        x xs v bank' t)
      (term : Jump m.checked v bb.endOp ys dst)
      (localStep : Observe p m model a invoke bank' t ys z)
      (next : Path code p m model a invoke dst v bank' z zs y) :
      Path code p m model a invoke (bb.number+1) u bank x (xs ++ ys ++ zs) y

variable {other : Invoke α S} {finalBank : Bank α}

theorem forwards (h : Observe p m model a invoke bank x ts y)
    (forward : ∀ {target c x y}, invoke target c x y → other target c x y) :
    Observe p m model a other bank x ts y := by
  induction h with
  | done => exact .done _
  | test taken _ ih => exact .test taken ih
  | passed args matched child _ ih => exact .passed args matched (forward child) ih
  | failed ref c _ ih => exact .failed ref c ih

theorem BlockRun.steps
    (h : BlockRun code p m model a invoke bb n ops r bank returned x ts t finalBank y) :
    Steps ops r ts t := by
  induction h with
  | nil => exact .nil _
  | more run _ _ _ ih => exact .cons run ih

theorem BlockRun.values
    (h : BlockRun code p m model a invoke bb n ops r bank returned x ts t finalBank y)
    (forward : ∀ {target c x y}, invoke target c x y → other target c x y)
    (agree : Holds model a r bank old) :
    HayateRustValueBlocks.ExecuteBlock p m model a other bb n ops r bank returned x ts t finalBank y ∧
      Holds model a t finalBank (HayateRustSwitches.finish code bb.number n ops old) := by
  induction h generalizing old with
  | nil => exact ⟨.nil _ _ _ _ _,agree⟩
  | more run now write rest ih =>
    obtain ⟨body,post⟩ := ih (agree.step run write)
    exact ⟨.more run (forwards now forward) body,post⟩

theorem Path.walk (h : Path code p m model a invoke pc r bank x ts y) :
    ∃ actual : Log α S, Walk m pc r actual := by
  induction h with
  | done => exact ⟨[],.done _⟩
  | @enter bb u v bank bank' x t z y dst xs ys zs atBlock run term edge next ih =>
    obtain ⟨gs,step⟩ := term.exit (m := m) ⟨a,t,z⟩ bb
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.enter atBlock run.steps step tail⟩

theorem Path.values (h : Path code p m model a invoke pc r bank x ts y)
    (forward : ∀ {target c x y}, invoke target c x y → other target c x y)
    (cert : HayateRustSwitches.valid p m code k = true)
    (agree : Holds model a r bank (k.known pc)) :
    ∃ actual, HayateRustValueBlocks.Execute p m model a other pc r bank x actual y ∧
      events actual = events ts := by
  obtain ⟨pre,blocks⟩ := Bool.and_eq_true_iff.mp cert
  induction h with
  | done => exact ⟨_,.done _ _ _,rfl⟩
  | @enter bb u v bank bank' x t z y dst xs ys zs atBlock run term edge next ih =>
    obtain ⟨_,path⟩ := next.walk
    have permitted := HayateRustReturnPlace.permits (Bool.and_eq_true_iff.mp pre).2 path
    obtain ⟨gs,step⟩ := term.exit (m := m) ⟨a,t,z⟩ bb
    obtain ⟨body,mid⟩ := run.values forward agree
    obtain ⟨post,tests⟩ := mid.exit step (List.all_eq_true.mp blocks _ atBlock) permitted
    obtain ⟨actual,tail,equal⟩ := ih post
    refine ⟨_,.enter atBlock body step (checksBefore tests (forwards edge forward)) tail,?_⟩
    have app : ∀ (s t : Log α S), events (s ++ t) = events s ++ events t :=
      fun _ _ => List.flatMap_append
    rw [app,app,erased,equal,app,app]
end
end FormalProof4FHE.HasteBoots.HayateRustRegisterPath
