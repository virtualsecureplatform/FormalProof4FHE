module
public import FormalProof4FHE.HasteBoots.HayateRustWordFlow

@[expose] public section
/-!
# Live scalar words at individual release instructions
-/
namespace FormalProof4FHE.HasteBoots.HayateRustLiveWords

open HayateRustSource HayateRustMir
open HayateRustSource.Words (Expr)
open HayateRustWordSites (expression reads)
open HayateRustTagReads (prior before successors observe kill)
open HayateRustWordFlow (entry exit calls extra needed)
open HayateRustRegisterView (Views)
open HayateRustTagOrigins (Origin)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d pc n : Nat} {bb : Block} {term : Terminator} {op : Instruction}
    {xs : List Statement} {ops : List Instruction} {ds : List Nat} {e : Expr}
    {r t : Register} {o : Origin} {shape : Views}
/-- The words still observable by a suffix. A call terminator may
    expand to two instructions, including a write after a visit. -/
def live (i j : Nat) (term : Terminator) : Nat → List Instruction → List Nat
  | _, [] => exit i j term
  | k, op :: ops => extra i j k ++ before (tags i) op (live i j term (k+1) ops)

theorem after_last (top : i < count) (hit : bb ∈ (methods i).blocks)
    (past : bb.statements.length ≤ k) : expression i bb.number k = none := by
  cases eq : expression i bb.number k with
  | none => rfl
  | some e =>
    obtain ⟨d,pos,_⟩ := (HayateRustWordSites.located top hit eq).1
    rw [List.getElem?_eq_none past] at pos
    contradiction
theorem calls_eq (top : i < count) (hit : bb ∈ (methods i).blocks)
    (past : bb.statements.length ≤ k) :
    live i bb.number bb.endOp k ops =
      prior (tags i) ops (exit i bb.number bb.endOp) := by
  induction ops generalizing k with
  | nil => rfl
  | cons op ops ih =>
    rw [live,extra,after_last top hit past,ih (Nat.le.step past)]
    rfl

theorem instructions_eq (bb : Block) :
    bb.instructions = bb.statements.map Statement.interpret ++ calls bb.endOp := by
  unfold Block.instructions
  cases bb.endOp <;> rfl
theorem statements_eq (top : i < count) (hit : bb ∈ (methods i).blocks)
    (len : k + xs.length = bb.statements.length)
    (h : needed i bb.number bb.endOp k xs = some ds) :
    live i bb.number bb.endOp k (xs.map Statement.interpret ++ calls bb.endOp) = ds := by
  induction xs generalizing k ds with
  | nil =>
    rw [needed] at h
    exact (calls_eq top hit (Nat.le_of_eq len.symm)).trans (Option.some.inj h)
  | cons st xs ih =>
    cases rest : needed i bb.number bb.endOp (k+1) xs with
    | none => simp [needed,rest] at h
    | some tail =>
      have ok : HayateRustWordFlow.fresh st tail = true := by
        apply Classical.byContradiction
        intro bad
        simp [needed,rest,bad] at h
      simp [needed,rest,ok] at h
      have next : k + 1 + xs.length = bb.statements.length := by
        simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using len
      rw [List.map_cons,List.cons_append,live,ih next rest]
      exact h

theorem start (top : i < count) (hit : bb ∈ (methods i).blocks)
    (mem : d ∈ live i bb.number bb.endOp 0 bb.instructions) : d ∈ entry i (bb.number+1) := by
  obtain ⟨ds,eq,sub⟩ := HayateRustWordFlow.block top hit
  rw [instructions_eq,statements_eq top hit (Nat.zero_add _) eq] at mem
  exact sub d mem
/-- Only an erased assignment can lose its input. The lookup includes
    writes performed by an unmonitored function at a terminator. -/
def discard (i j k : Nat) : Bool :=
  match (methods i).blocks.find? (fun b => b.number == j) with
  | none => false
  | some bb =>
    match bb.instructions.drop k with
    | .put d .any :: tail => !((live i j bb.endOp (k+1) tail).contains d)
    | _ => false

theorem retain (hit : (methods i).blocks.find? (fun b => b.number == bb.number) = some bb)
    (rest : bb.instructions.drop k = op :: ops)
    (observed : ∀ d, op = .put d .any → d ∈ live i bb.number bb.endOp (k+1) ops) :
    discard i bb.number k = false := by
  simp only [discard,hit,rest]
  cases op with
  | put d rhs =>
    cases rhs with
    | any => simp [observed d rfl]
    | _ => rfl
  | _ => rfl

theorem at_exit (hit : (methods i).blocks.find? (fun b => b.number == bb.number) = some bb) :
    discard i bb.number bb.instructions.length = false := by
  simp only [discard,hit,List.drop_length]
end
end FormalProof4FHE.HasteBoots.HayateRustLiveWords
