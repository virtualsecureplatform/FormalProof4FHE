module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Assertions
public import FormalProof4FHE.HasteBoots.HayateRustSource.Views

@[expose] public section
/-!
# Compiler assertion sites and the ordinary comparison write in each block
-/
namespace FormalProof4FHE.HasteBoots.HayateRustAssertSites

open HayateRustMir HayateRustSource HayateRustSource.Assertions
open HayateRustRegisterView (View)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d : Nat} {bb : Block} {t : Test} {op : Operand}
def lookup (i j : Nat) := (tests i).find? (fun t => t.number == j)

def allowed (i d : Nat) : Operand → Bool
  | .literal n => decide (n < 2^64)
  | .reg src => decide (src ≠ d ∧ tags i src = .separate)

def divisor : Kind → Operand → Bool
  | .bound, _ => true
  | _, .literal 0 => true
  | _, _ => false

def lastSlot (bb : Block) : Option Nat :=
  match bb.statements.getLast? with
  | some (.other d) => some d
  | _ => none

def wellFormed (i : Nat) (bb : Block) (k : Nat) (t : Test) :=
  decide (t.target = k ∧ t.ordinal + 1 = bb.statements.length ∧
    lastSlot bb = some t.slot ∧ tags i t.slot = .separate) &&
  ((producers i).write bb.number t.ordinal).isNone &&
  allowed i t.slot t.left && allowed i t.slot t.right && divisor t.kind t.right

def check (i : Nat) (bb : Block) : Bool :=
  match lookup i bb.number, bb.endOp with
  | some t, .assertOk k => wellFormed i bb k t
  | some _, _ | none, .assertOk _ => false
  | none, _ => true

def valid (i : Nat) :=
  (methods i).blocks.all (check i) &&
  (tests i).all (fun t => (methods i).blocks.any (fun b => b.number == t.number)) &&
  decide ((tests i).map Test.number).Nodup

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 68000 in
theorem verified : (List.range count).all valid = true := by decide +kernel

theorem checked (top : i < count) (hit : bb ∈ (methods i).blocks) :
    check i bb = true := by
  have h := List.all_eq_true.mp verified i (List.mem_range.mpr top)
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1 bb hit

theorem lookup_number (hit : lookup i j = some t) : t.number = j :=
  beq_iff_eq.mp (List.find?_some (p := fun u : Test => u.number == j) hit)

theorem associated (top : i < count) (hit : bb ∈ (methods i).blocks)
    (present : lookup i bb.number = some t) :
    bb.endOp = .assertOk t.target ∧ wellFormed i bb t.target t = true := by
  have h := checked top hit
  unfold check at h
  rw [present] at h
  cases e : bb.endOp <;> rw [e] at h <;> try contradiction
  have target := h
  simp only [wellFormed,Bool.and_eq_true,decide_eq_true_eq] at target
  rw [target.1.1.1.1.1]
  exact ⟨rfl,h⟩

theorem covered (top : i < count) (hit : bb ∈ (methods i).blocks)
    (endOp : bb.endOp = .assertOk k) :
    ∃ t, lookup i bb.number = some t ∧ t.target = k := by
  have h := checked top hit
  unfold check at h
  rw [endOp] at h
  cases e : lookup i bb.number with
  | none => rw [e] at h; contradiction
  | some t =>
    have eq := (associated top hit e).1
    rw [endOp] at eq
    exact ⟨t,rfl,(Terminator.assertOk.inj eq).symm⟩

theorem final_slot (h : lastSlot bb = some d) : bb.statements.getLast? = some (.other d) := by
  unfold lastSlot at h
  split at h
  · rename_i v eq
    rw [eq,Option.some.inj h]
  · contradiction

structure Position (i : Nat) (bb : Block) (t : Test) : Prop where
  branch : bb.endOp = .assertOk t.target
  length : t.ordinal + 1 = bb.statements.length
  last : bb.statements.getLast? = some (.other t.slot)
  separate : tags i t.slot = .separate
  producer : (producers i).write bb.number t.ordinal = none
  left : allowed i t.slot t.left = true
  right : allowed i t.slot t.right = true
  test : divisor t.kind t.right = true

theorem position (top : i < count) (hit : bb ∈ (methods i).blocks)
    (present : lookup i bb.number = some t) : Position i bb t := by
  obtain ⟨branch,h⟩ := associated top hit present
  simp only [wellFormed,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨_,length,last,view⟩,prod⟩,left⟩,right⟩,valid⟩ := h
  exact ⟨branch,length,final_slot last,view,prod,left,right,valid⟩

theorem Position.instruction (h : Position i bb t) :
    bb.instructions[t.ordinal]? = some (.put t.slot .any) := by
  have last := h.last
  rw [List.getLast?_eq_getElem?,← h.length,Nat.add_sub_cancel] at last
  simp only [Block.instructions,h.branch,List.append_nil,List.getElem?_map,last]
  rfl

private theorem first (xs : List Test) (nd : (xs.map Test.number).Nodup) (mem : t ∈ xs) :
    xs.find? (fun u => u.number == t.number) = some t := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with rfl|h
    · simp
    · have ne : x.number ≠ t.number := fun eq =>
        nd.1 (List.mem_map.mpr ⟨t,h,eq.symm⟩)
      simpa [List.find?,beq_eq_false_iff_ne.mpr ne] using ih nd.2 h

theorem actual (top : i < count) (mem : t ∈ tests i) :
    ∃ bb ∈ (methods i).blocks, bb.number = t.number ∧
      lookup i bb.number = some t ∧ Position i bb t := by
  have h := List.all_eq_true.mp verified i (List.mem_range.mpr top)
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨bb,hit,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.1.2 t mem)
  have atBlock := beq_iff_eq.mp eq
  have selected : lookup i bb.number = some t := by
    rw [atBlock]
    exact first _ h.2 mem
  exact ⟨bb,hit,atBlock,selected,position top hit selected⟩
end
end FormalProof4FHE.HasteBoots.HayateRustAssertSites
