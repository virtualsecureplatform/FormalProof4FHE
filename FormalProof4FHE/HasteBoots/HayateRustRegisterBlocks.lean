module
public import FormalProof4FHE.HasteBoots.HayateRustRegisterReads

@[expose] public section
/-!
# Normal returns with mutable local registers
-/
namespace FormalProof4FHE.HasteBoots.HayateRustRegisterBlocks

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustProvenance HayateRustRun HayateRustOperands
open HayateRustAvailable (Log)
open HayateRustBranches
open HayateRustLocalSteps (Perform)
open HayateRustRegisterReads
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {a c : Call α} {m : Method} {q : Equations}
    {p : HayateRustAssignments.Program} {k : Partition} {pc dst : Nat} {b : Bool} {f : Locals}
    {j l : Journal α} {ref : SiteRef} {x y : S} {ts : Log α S} {invoke : Invoke α S}
variable {bb idx : Nat} {ops : List Instruction} {u v : Register} {f' : Locals}
    {strong : Invoke α S}
/-- A Rust basic block executes its ordered instructions. The reads at
    each instruction occur before its destination write, even when a
    register occurs on both sides of the assignment. -/
inductive ExecuteBlock (p : HayateRustAssignments.Program) (m : Method) (model : Model α)
    (a : Call α) (invoke : Invoke α S) (bb : Nat) :
    Nat → List Instruction → Register → Locals → Journal α → S → Log α S →
    Register → Locals → Journal α → S → Prop
  | nil (n u f j x : _) : ExecuteBlock p m model a invoke bb n [] u f j x [] u f j x
  | more {op ops n u v w f f' j t l x z y xs ys : _}
      (run : Step op u xs v)
      (now : Observe p m model a invoke f j x xs z t)
      (rest : ExecuteBlock p m model a invoke bb (n+1) ops v
        (update op (p.write bb n) f) t z ys w f' l y) :
      ExecuteBlock p m model a invoke bb n (op :: ops) u f j x (xs ++ ys) w f' l y

theorem ExecuteBlock.perform
    (sub : ∀ {target a x y}, invoke target a x y → strong target a x y)
    (h : ExecuteBlock p m model a invoke bb idx ops u f j x ts v f' l y)
    (cert : ∀ b, k.allow (bb+1) b = true → body p q k bb b idx ops = true)
    (initial : Aligned k (bb+1) model a f j) :
    Steps ops u ts v ∧ Perform q m model a strong j x ts y l ∧
      Aligned k (bb+1) model a f' l := by
  induction h with
  | nil => exact ⟨.nil _,.done _ _,initial⟩
  | @more op ops n u v w f f' j t l x z y xs ys run now _ ih =>
    simp only [body,Bool.and_eq_true] at cert
    have ok := instruction (p := p) (q := q) (k := k) (pc := bb+1)
      (fun b hb => (cert b hb).1.1) run
    obtain ⟨call,kept⟩ := now.performed sub ok initial
    have mid := (kept.aligned initial).write (op := op) (v := p.write bb n)
      (fun b hb => (cert b hb).1.2)
    obtain ⟨steps,out,tail⟩ := ih (fun b hb => (cert b hb).2) mid
    exact ⟨.cons run steps,concatenate call out,tail⟩

theorem jumped {block : Block} {dests : Destinations}
    (sub : ∀ {target a x y}, invoke target a x y → strong target a x y)
    (exit : Exit m block u dests ts dst)
    (trace : Observe p m model a invoke f j x ts y l)
    (cert : ∀ b, k.allow (block.number+1) b = true → exitOk p q m k block b dests = true)
    (initial : Aligned k (block.number+1) model a f j) :
    Perform q m model a strong j x ts y l ∧ Aligned k dst model a f l := by
  cases exit with
  | goto target =>
    cases trace
    exact ⟨.done _ _,initial.jump (gs := []) cert (fun _ _ => rfl)⟩
  | @branch arms arm witness member _ =>
    have ok : ∀ b, k.allow (block.number+1) b = true →
        HayateRustProvenance.arm p q m k block b arm = true :=
      fun b hb => List.all_eq_true.mp (cert b hb) _ member
    obtain ⟨out,kept⟩ := trace.performed sub (arm_ok _ ok) initial
    refine ⟨out,(kept.aligned initial).jump (gs := checks m block arm.dst)
      (fun b hb => (Bool.and_eq_true_iff.mp (ok b hb)).2) ?_⟩
    intro b hb
    apply List.all_eq_true.mpr
    intro g hg
    exact kept.guards g (List.mem_append_left _ (List.mem_map_of_mem hg)) b hb
/-- A frame may execute any number of Rust blocks. The return marker
    does not reset register contents in the caller. -/
inductive Execute (p : HayateRustAssignments.Program) (m : Method) (model : Model α)
    (a : Call α) (invoke : Invoke α S) :
    Nat → Register → Locals → Journal α → S → Log α S → S → Journal α → Prop
  | done (u f j x : _) : Execute p m model a invoke 0 u f j x [] x j
  | enter {bb u v f f' j r w l x t z y dst xs ys zs : _}
      (atBlock : bb ∈ m.blocks)
      (code : ExecuteBlock p m model a invoke bb.number 0 bb.instructions u f j x xs v f' r t)
      (term : Exit m bb v (bb.endOp.exits m.checked) ys dst)
      (localStep : Observe p m model a invoke f' r t ys z w)
      (next : Execute p m model a invoke dst v f' w z zs y l) :
      Execute p m model a invoke (bb.number+1) u f j x (xs ++ ys ++ zs) y l

theorem on_path (cert : valid p q m k = true) (allowed : k.allow pc b = true) :
    path p q m k b = true := by
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp cert
  cases b
  · exact first
  rcases Bool.or_eq_true_iff.mp second with eq|ok
  · rw [Partition.allow,of_decide_eq_true eq] at allowed
    cases allowed
  · exact ok

theorem Execute.performed (sub : ∀ {target a x y}, invoke target a x y → strong target a x y)
    (h : Execute p m model a invoke pc u f j x ts y l)
    (cert : valid p q m k = true) (initial : Aligned k pc model a f j) :
    Walk m pc u ts ∧ Perform q m model a strong j x ts y l := by
  induction h with
  | done => exact ⟨.done _,.done _ _⟩
  | @enter bb u v f f' j r w l x t z y dst xs ys zs atBlock code term edge _ ih =>
    have ok : ∀ b, k.allow (bb.number+1) b = true →
        body p q k bb.number b 0 bb.instructions = true ∧
        exitOk p q m k bb b (bb.endOp.exits m.checked) = true := by
      intro b hb
      have active := on_path cert hb
      have pass := List.all_eq_true.mp (Bool.and_eq_true_iff.mp active).2 _ atBlock
      simp only [hb,Bool.not_true,Bool.false_or,Bool.and_eq_true] at pass
      exact pass
    obtain ⟨step,first,ready⟩ := code.perform sub (q := q) (fun b hb => (ok b hb).1) initial
    obtain ⟨middle,after⟩ := jumped sub term edge (q := q) (fun b hb => (ok b hb).2) ready
    obtain ⟨later,rest⟩ := ih after
    exact ⟨.enter atBlock step term later,concatenate (concatenate first middle) rest⟩
end
end FormalProof4FHE.HasteBoots.HayateRustRegisterBlocks
