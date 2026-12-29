module
public import FormalProof4FHE.HasteBoots.HayateRustValueReads
public import FormalProof4FHE.HasteBoots.HayateRustActiveRegisters

@[expose] public section
/-!
# Execution of normal verifier blocks using computed local values
-/
namespace FormalProof4FHE.HasteBoots.HayateRustValueBlocks

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustRun HayateRustOperands HayateRustDataFlow
open HayateRustAvailable (Log)
open HayateRustSnapshots HayateRustCells
open HayateRustFrozen
open HayateRustValueReads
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
variable {r t : Register} {bb : Block} {dest : Destinations} {ents : Entries}
    {xs ys : Log α S} {ops : List Instruction}
/-- The live register bank contains values, with one temporary for
    the return of a split call instruction. There is no journal in
    the operational rules. -/
inductive ExecuteBlock (p : HayateRustAssignments.Program) (m : Method) (model : Model α)
    (a : Call α) (invoke : Invoke α S) (bb : Block) :
    Nat → List Instruction → Register → Bank α → Value α → S → Log α S →
    Register → Bank α → S → Prop
  | nil (n u z prev x : _) :
      ExecuteBlock p m model a invoke bb n [] u z prev x [] u z x
  | more {op ops n u v w z z' prev x t y xs ys : _}
      (run : Step op u xs v)
      (now : Observe p m model a invoke z x xs t)
      (rest : ExecuteBlock p m model a invoke bb (n+1) ops v
        (assign model a op (p.write bb.number n) z (direct prev xs op)) (result xs)
        t ys w z' y) :
      ExecuteBlock p m model a invoke bb n (op :: ops) u z prev x (xs ++ ys) w z' y

inductive Execute (p : HayateRustAssignments.Program) (m : Method) (model : Model α)
    (a : Call α) (invoke : Invoke α S) :
    Nat → Register → Bank α → S → Log α S → S → Prop
  | done (u z x : _) : Execute p m model a invoke 0 u z x [] x
  | enter {bb u v bank bank' x t z y dst xs ys zs : _}
      (atBlock : bb ∈ m.blocks)
      (code : ExecuteBlock p m model a invoke bb 0 bb.instructions u bank (.fields [])
        x xs v bank' t)
      (term : Exit m bb v (bb.endOp.exits m.checked) ys dst)
      (localStep : Observe p m model a invoke bank' t ys z)
      (next : Execute p m model a invoke dst v bank' z zs y) :
      Execute p m model a invoke (bb.number+1) u bank x (xs ++ ys ++ zs) y

variable {other : Invoke α S} {finalBank : Bank α}

theorem ExecuteBlock.symbolic
    (h : ExecuteBlock p m model a invoke bb n ops r bank returned x ts t finalBank y)
    (forward : ∀ {target c x y}, invoke target c x y → other target c x y)
    (st : Stable model a bits j f bank)
    (saved : Immediate bits j slot returned)
    (ok : (HayateRustSnapshots.inspect p m bb.number n ops bits slot).1 = true) :
    ∃ f' l, HayateRustActiveRegisters.ExecuteBlock p m model a other bb
      n ops r f j x ts t f' l y ∧
      Stable model a (HayateRustSnapshots.inspect p m bb.number n ops bits slot).2
        l f' finalBank := by
  induction h generalizing bits j f slot with
  | nil => exact ⟨f,j,.nil _ _ _ _ _,st⟩
  | more run now rest ih =>
    rw [HayateRustSnapshots.inspect] at ok ⊢
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨allowed,correct⟩ := Bool.and_eq_true_iff.mp head
    obtain ⟨k,path,rhs,prev⟩ := instruction run allowed st saved
    obtain ⟨first,mid⟩ := now.lift forward st path
    obtain ⟨f',l,code,after⟩ := ih (mid.write rhs correct) prev tail
    exact ⟨f',l,.more run first code,after⟩

theorem Execute.symbolic
    (h : Execute p m model a invoke pc r bank x ts y)
    (forward : ∀ {target c x y}, invoke target c x y → other target c x y)
    (cert : HayateRustSnapshots.valid p m ents = true)
    (st : pc ≠ 0 → Stable model a (ents pc) j f bank) :
    ∃ l, HayateRustActiveRegisters.Execute p m model a other pc r f j x ts y l := by
  induction h generalizing j f with
  | done => exact ⟨j,.done _ _ _ _⟩
  | enter atBlock code term edge next ih =>
    obtain ⟨tests,blocks⟩ := Bool.and_eq_true_iff.mp cert
    obtain ⟨inside,out⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp blocks _ atBlock)
    obtain ⟨f',r',body,mid⟩ := code.symbolic forward (st (Nat.succ_ne_zero _))
      (slot := none) immediate_none inside
    obtain ⟨bits',t,path,sub⟩ := jump term tests out r'
    obtain ⟨post,ready⟩ := edge.lift forward mid path
    obtain ⟨l,go⟩ := ih (j := t) (f := f') (fun neq => ready.join (sub neq))
    exact ⟨l,.enter atBlock body term post go⟩
end
end FormalProof4FHE.HasteBoots.HayateRustValueBlocks
