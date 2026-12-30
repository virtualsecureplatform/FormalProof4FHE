module
public import FormalProof4FHE.HasteBoots.HayateRustWordInventory

@[expose] public section
/-!
# Exact positions in the release word inventory
-/
namespace FormalProof4FHE.HasteBoots.HayateRustWordPositions

open HayateRustSource HayateRustMir
open HayateRustLiveWords (live)
open HayateRustWordSites (expression)
open HayateRustTagReads (before)
open HayateRustWordFlow (extra exit)
open HayateRustWordInventory (scan request rows)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d : Nat} {bb : Block} {op : Instruction}
    {ops : List Instruction} {ds : List Nat}
variable {b : Bool}
theorem scan_live (i : Nat) (bb : Block) (k : Nat) (ops : List Instruction) :
    (scan i bb k ops).1 = live i bb.number bb.endOp k ops := by
  induction ops generalizing k with
  | nil => rfl
  | cons op ops ih => simp only [scan,live,ih]

def status (i : Nat) (bb : Block) (k : Nat) : List Instruction → Option Bool
  | [] => none
  | op :: ops => (request i bb k op).map fun d =>
      (live i bb.number bb.endOp (k+1) ops).contains d

theorem advance :
    (j,b) ∈ (scan i bb k (op :: ops)).2 ↔
      (j = k ∧ status i bb k (op :: ops) = some b) ∨ (j,b) ∈ (scan i bb (k+1) ops).2 := by
  cases h : request i bb k op with
  | none => simp [scan,h,status]
  | some d =>
    simp only [scan,h,status,scan_live,Option.map_some,List.mem_cons,Prod.mk.injEq,Option.some.injEq]
    rw [eq_comm (a := b)]
theorem locate :
    (j,b) ∈ (scan i bb k ops).2 ↔
      k ≤ j ∧ status i bb j (ops.drop (j-k)) = some b := by
  induction ops generalizing k with
  | nil => simp [scan,status]
  | cons op ops ih =>
    rw [advance,ih]
    by_cases eq : j = k
    · subst j
      simp [Nat.not_succ_le_self]
    by_cases lt : j < k
    · simp [eq,Nat.not_le_of_gt lt,Nat.not_le_of_gt (Nat.lt_succ_of_lt lt)]
    · have less : k < j := by omega
      have pos : j-k = (j-(k+1))+1 := by omega
      simp only [eq,false_and,false_or,less,Nat.succ_le_iff,Nat.le_of_lt less,true_and,pos,List.drop_succ_cons]

theorem at_position : (j,b) ∈ rows i bb ↔
    status i bb j (bb.instructions.drop j) = some b := by
  simp [rows,locate]
theorem nodup :
    ((scan i bb k ops).2.map Prod.fst).Nodup := by
  induction ops generalizing k with
  | nil => exact List.nodup_nil
  | cons op ops ih =>
    cases h : request i bb k op with
    | none => simp only [scan,h]; exact ih
    | some d =>
      simp only [scan,h,List.map_cons,List.nodup_cons]
      refine ⟨?_,ih⟩
      intro mem
      obtain ⟨⟨j,b⟩,found,rfl⟩ := List.mem_map.mp mem
      exact Nat.not_succ_le_self j (locate.mp found).1

theorem unique (i : Nat) (bb : Block) :
    ((rows i bb).map Prod.fst).Nodup := nodup
end
end FormalProof4FHE.HasteBoots.HayateRustWordPositions
