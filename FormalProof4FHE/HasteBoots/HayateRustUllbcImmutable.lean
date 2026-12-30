module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcReadOnly
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStaticUse

@[expose] public section
/-!
# Global declarations are immutable across library calls, drops and control flow
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcImmutable

open HayateRustUllbc HayateRustUllbcHeap
open HayateRustUllbcRvalue (step evaluate assign borrow binary)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcStore (write)
open HayateRustUllbcCall (Service invoke resolve)
open HayateRustUllbcExit (Dispose drop readBits leave)
open HayateRustUllbcBlock (call run)
open HayateRustUllbcReadOnly
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {mem out : Heap} {p : Place} {v : Datum} {k : Nat} {x : Operand} {xs : List Operand}
    {vs : List Datum} {rhs : Value} {md : Operand} {f : BinOp} {st : Step} {ops : List Step}
    {target : Target} {lib : Service} {cleanup : Dispose} {dest : HayateRustUllbcCall.Function}
    {inv : Invocation} {term : End} {checked : Bool} {i j n : Nat} {pc : Option Nat}
    {bb : BasicBlock}
theorem resolved (h : resolve mem target = some (dest,out)) (k : Nat) :
    out (.global k) = mem (.global k) := by
  cases target with
  | direct | trait => cases h; rfl
  | indirect x =>
    rw [resolve] at h
    obtain ⟨⟨fn,after⟩,got,eq⟩ := Option.bind_eq_some_iff.mp h
    cases fn <;> cases eq
    exact moved got k
theorem invoked (h : invoke lib mem inv = some (v,out)) (k : Nat) :
    out (.global k) = mem (.global k) := by
  obtain ⟨req,current,reply,changed,got,_,_,changes,w⟩ := HayateRustUllbcCall.invoked h
  obtain ⟨_,_,mid,found,args⟩ := HayateRustUllbcCall.prepared got
  exact (written w k).trans ((HayateRustUllbcEffects.global changes k).trans
    ((operands args k).trans (resolved found k)))

theorem called (h : call lib mem term = some out) (k : Nat) :
    out (.global k) = mem (.global k) := by
  cases term with
  | call =>
    rw [call] at h
    obtain ⟨⟨u,m⟩,ok,eq⟩ := Option.map_eq_some_iff.mp h
    subst out
    exact invoked ok k
  | _ => cases h; rfl

theorem dropped (h : drop cleanup mem p i = some out) (k : Nat) :
    out (.global k) = mem (.global k) := by
  rw [drop] at h
  obtain ⟨⟨v,next⟩,got,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨changes,_,act⟩ := Option.bind_eq_some_iff.mp h
  exact (HayateRustUllbcEffects.global act k).trans (moved got k)

theorem bits (h : readBits mem x = some (n,out)) (k : Nat) :
    out (.global k) = mem (.global k) := by
  obtain ⟨v,_,_,ok⟩ := HayateRustUllbcExit.bits h
  exact moved ok k
theorem exited (h : leave cleanup checked mem term = some (pc,out)) (k : Nat) :
    out (.global k) = mem (.global k) := by
  cases term with
  | abort => cases h
  | jump | call => cases h; rfl
  | ret =>
    rw [leave] at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rfl
  | drop =>
    rw [leave] at h
    obtain ⟨_,d,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact dropped d k
  | check | bool | switchInt =>
    rw [leave] at h
    obtain ⟨⟨_,_⟩,get,eq⟩ := Option.bind_eq_some_iff.mp h
    simp only at eq
    try split at eq
    all_goals cases eq <;> exact bits get k

theorem block (h : run lib cleanup i bb mem = some (pc,out)) (k : Nat) :
    out (.global k) = mem (.global k) := by
  rw [run] at h
  obtain ⟨_,body,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,op,finish⟩ := Option.bind_eq_some_iff.mp h
  exact (exited finish k).trans ((called op k).trans (statements body k))

theorem execution (h : HayateRustUllbcExecute.run lib cleanup i n pc mem = some out) (k : Nat) :
    out (.global k) = mem (.global k) := by
  induction n generalizing pc mem with
  | zero => cases pc <;> cases h; rfl
  | succ n ih =>
    cases pc with
    | none => cases h; rfl
    | some j =>
      obtain ⟨_,_,_,_,ran,tail⟩ := HayateRustUllbcExecute.split h
      exact (ih tail).trans (block ran k)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcImmutable
