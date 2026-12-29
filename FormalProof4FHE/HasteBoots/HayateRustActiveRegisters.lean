module
public import FormalProof4FHE.HasteBoots.HayateRustSafeReads
public import FormalProof4FHE.HasteBoots.HayateRustRegisterBlocks

@[expose] public section
/-!
# Recover register dependencies from the executed instructions
-/
namespace FormalProof4FHE.HasteBoots.HayateRustActiveRegisters

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustProvenance HayateRustRun HayateRustOperands
open HayateRustAvailable (Log)
open HayateRustBranches
open HayateRustLocalSteps (Perform)
open HayateRustDefined
open HayateRustInitialization (post Entries)
open HayateRustSafeReads (Observe)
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
variable {bits : Nat} {block : Block} {ents : Entries}
/-- A Rust basic block executes its ordered instructions. The reads at
    each instruction occur before its destination write, even when a
    register occurs on both sides of the assignment. -/
inductive ExecuteBlock (p : HayateRustAssignments.Program) (m : Method) (model : Model α)
    (a : Call α) (invoke : Invoke α S) (bb : Block) :
    Nat → List Instruction → Register → Locals → Journal α → S → Log α S →
    Register → Locals → Journal α → S → Prop
  | nil (n u f j x : _) : ExecuteBlock p m model a invoke bb n [] u f j x [] u f j x
  | more {op ops n u v w f f' j t l x z y xs ys : _}
      (run : Step op u xs v)
      (now : Observe p m model a invoke f j x xs z t)
      (rest : ExecuteBlock p m model a invoke bb (n+1) ops v
        (update op (p.write bb.number n) f) t z ys w f' l y) :
      ExecuteBlock p m model a invoke bb n (op :: ops) u f j x (xs ++ ys) w f' l y

theorem ExecuteBlock.verified
    (h : ExecuteBlock p m model a invoke block idx ops u f j x ts v f' l y)
    (cert : ∀ b, k.allow (block.number+1) b = true → body p q k block.number b idx ops = true)
    (initial : Aligned k (block.number+1) model a f j)
    (has : Has m u f bits)
    (access : (HayateRustInitialization.inspect p k m block idx ops bits).1 = true)
    (final : post block.endOp = true → m.checked = true → v 0 = 0) :
    HayateRustRegisterBlocks.ExecuteBlock p m model a invoke block.number idx ops
      u f j x ts v f' l y ∧
    Has m v f' (HayateRustInitialization.inspect p k m block idx ops bits).2 := by
  induction h generalizing bits with
  | nil => exact ⟨.nil _ _ _ _ _,has⟩
  | @more op ops n u v w f f' j t l x z y xs ys run now rest ih =>
    simp only [body,Bool.and_eq_true] at cert
    rw [HayateRustInitialization.inspect] at access ⊢
    obtain ⟨can,tail⟩ := Bool.and_eq_true_iff.mp access
    have safe := HayateRustSafeReads.instruction has (initial _ Current.actual).1 can run (by
      intro ret checked
      obtain ⟨tag,empty⟩ := Bool.and_eq_true_iff.mp ret
      cases ops
      · cases rest
        exact final tag checked
      · cases empty)
    have first := now.checked safe
    have ok := HayateRustRegisterReads.instruction
      (p := p) (q := q) (k := k) (pc := block.number+1)
      (fun b hb => (cert b hb).1.1) run
    have forward : ∀ {target c x y}, invoke target c x y → invoke target c x y := fun h => h
    have kept := (first.performed forward ok initial).2
    have mid := (kept.aligned initial).write (op := op) (v := p.write block.number n)
      (fun b hb => (cert b hb).1.2)
    obtain ⟨body',after⟩ := ih (fun b hb => (cert b hb).2) mid (step has run) tail final
    exact ⟨.more run first body',after⟩
/-- A frame may execute any number of Rust blocks. The return marker
    does not reset register contents in the caller. -/
inductive Execute (p : HayateRustAssignments.Program) (m : Method) (model : Model α)
    (a : Call α) (invoke : Invoke α S) :
    Nat → Register → Locals → Journal α → S → Log α S → S → Journal α → Prop
  | done (u f j x : _) : Execute p m model a invoke 0 u f j x [] x j
  | enter {bb u v f f' j r w l x t z y dst xs ys zs : _}
      (atBlock : bb ∈ m.blocks)
      (code : ExecuteBlock p m model a invoke bb 0 bb.instructions u f j x xs v f' r t)
      (term : Exit m bb v (bb.endOp.exits m.checked) ys dst)
      (localStep : Observe p m model a invoke f' r t ys z w)
      (next : Execute p m model a invoke dst v f' w z zs y l) :
      Execute p m model a invoke (bb.number+1) u f j x (xs ++ ys ++ zs) y l

theorem Execute.verified
    (h : Execute p m model a invoke pc u f j x ts y l)
    (cert : HayateRustProvenance.valid p q m k = true)
    (masks : HayateRustInitialization.valid p k m ents = true)
    (initial : Aligned k pc model a f j) (has : Has m u f (ents pc)) :
    HayateRustRegisterBlocks.Execute p m model a invoke pc u f j x ts y l := by
  induction h with
  | done => exact .done _ _ _ _
  | @enter bb u v f f' j r w l x t z y dst xs ys zs atBlock code term edge _ ih =>
    have ok : ∀ b, k.allow (bb.number+1) b = true →
        body p q k bb.number b 0 bb.instructions = true ∧
        exitOk p q m k bb b (bb.endOp.exits m.checked) = true := by
      intro b hb
      have active := HayateRustRegisterBlocks.on_path cert hb
      have pass := List.all_eq_true.mp (Bool.and_eq_true_iff.mp active).2 _ atBlock
      simp only [hb,Bool.not_true,Bool.false_or,Bool.and_eq_true] at pass
      exact pass
    have available := List.all_eq_true.mp (Bool.and_eq_true_iff.mp masks).2 _ atBlock
    obtain ⟨localOk,exitOk⟩ := Bool.and_eq_true_iff.mp available
    obtain ⟨first,known⟩ := code.verified (q := q) (fun b hb => (ok b hb).1)
      initial has localOk (HayateRustInitialization.on_return term)
    have forward : ∀ {target c s t}, invoke target c s t → invoke target c s t := fun h => h
    have ready := (first.perform forward (q := q) (fun b hb => (ok b hb).1) initial).2.2
    obtain ⟨exitSafe,after⟩ := HayateRustSafeReads.exit known
      (ready _ Current.actual).1 exitOk term
    have next := edge.checked exitSafe
    have aligned := (HayateRustRegisterBlocks.jumped forward term next
      (q := q) (fun b hb => (ok b hb).2) ready).2
    exact .enter atBlock first term next (ih aligned after)
end
end FormalProof4FHE.HasteBoots.HayateRustActiveRegisters
