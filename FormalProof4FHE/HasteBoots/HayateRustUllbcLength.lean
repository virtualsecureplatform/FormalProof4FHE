module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcResume

@[expose] public section
/-!
# Certify exact block budgets along all possible returning paths
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLength

open HayateRustUllbc HayateRustUllbcHeap
open HayateRustUllbcCall (Service)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcConditions (source)
open HayateRustUllbcFrame (Image enter)
open HayateRustCalls (Call)
open HayateRustUllbcCall (prepare Reply)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcExecute (invoke run)
open HayateRustUllbcExit (leave choose)
open HayateRustUllbcResume (advance unroll)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {i j fuel gas : Nat} {pc : Option Nat} {mem after : Heap}
    {lib : Service} {cleanup : Dispose} {a : Call α} {image : Image} {v : Datum}
variable {e : End} {b : Bool} {raw : BasicBlock}
def targets : End → List (Option Nat)
  | .abort _ => []
  | .ret => [none]
  | .jump j | .call _ j _ | .drop _ _ j _ | .check _ _ _ j _ => [some j]
  | .bool _ y n => [some y,some n]
  | .switchInt _ entries fallback => some fallback :: entries.map (fun x => some x.2)

theorem chosen (n d : Nat) (table : List (Nat × Nat)) :
    some (choose n d table) ∈ (some d :: table.map (fun x => some x.2)) := by
  induction table with
  | nil => exact List.mem_cons_self
  | cons p ps ih =>
    obtain ⟨v,j⟩ := p
    rw [choose,List.map_cons]
    split
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp ih with eq | mem
      · exact List.mem_cons.mpr (.inl eq)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)

theorem destination (ok : leave cleanup b mem e = some (pc,after)) : pc ∈ targets e := by
  cases e with
  | abort => contradiction
  | ret | drop =>
    rw [leave] at ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact List.mem_cons_self
  | jump | call => cases ok; exact List.mem_cons_self
  | check => rw [(HayateRustUllbcExit.asserted ok).1]; exact List.mem_cons_self
  | bool =>
    rcases HayateRustUllbcExit.branch ok with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self
  | switchInt =>
    obtain ⟨_,_,rfl⟩ := HayateRustUllbcExit.switch ok
    exact chosen _ _ _

theorem branch (ok : HayateRustUllbcBlock.run lib cleanup i raw mem = some (pc,after)) :
    pc ∈ targets raw.exit := by
  rw [HayateRustUllbcBlock.run] at ok
  obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,exit⟩ := Option.bind_eq_some_iff.mp step
  exact destination exit
/-- Static certificate that every normal return occurs after exactly
    this many blocks. An abort has no normal continuation. -/
def exactLength (i : Nat) : Nat → Option Nat → Bool
  | 0, none => true
  | 0, some _ | _+1, none => false
  | n+1, some j =>
    match source i j with
    | none => false
    | some raw => (targets raw.exit).all (exactLength i n)

theorem tighten (cert : exactLength i gas pc = true)
    (ok : run lib cleanup i fuel pc mem = some after) :
    gas ≤ fuel ∧ run lib cleanup i gas pc mem = some after := by
  induction gas generalizing fuel pc mem with
  | zero =>
    cases pc with
    | some => contradiction
    | none =>
      cases fuel <;> exact ⟨Nat.zero_le _,ok⟩
  | succ gas ih =>
    cases pc with
    | none => contradiction
    | some j =>
      cases fuel with
      | zero => contradiction
      | succ fuel =>
        obtain ⟨raw,next,middle,hit,exec,tail⟩ := HayateRustUllbcExecute.split ok
        rw [exactLength,hit] at cert
        obtain ⟨len,done⟩ := ih (List.all_eq_true.mp cert next (branch exec)) tail
        refine ⟨Nat.succ_le_succ len,?_⟩
        simpa only [run,hit,Option.bind_eq_bind,Option.bind_some,exec] using done

theorem budget (cert : exactLength i gas (some 0) = true) :
    invoke lib cleanup i fuel a image = some v ↔
      gas ≤ fuel ∧ invoke lib cleanup i gas a image = some v := by
  constructor
  · intro ok
    obtain ⟨before,out,init,ran,read⟩ := HayateRustUllbcExecute.completed ok
    obtain ⟨le,done⟩ := tighten cert ran
    exact ⟨le,by simp only [invoke,init,Option.bind_eq_bind,Option.bind_some,done,read]⟩
  · rintro ⟨le,done⟩
    exact HayateRustUllbcExecute.extend done le
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLength
