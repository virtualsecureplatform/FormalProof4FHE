module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTypes

@[expose] public section
/-!
# Preserve storage death and move order between verifier instructions
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSchedule

open HayateRustUllbc HayateRustUllbcHeap
open HayateRustUllbcStore (replace)
open HayateRustUllbcWords (kept)
open HayateRustUllbcRvalue (step)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {mem after : Heap} {xs : List Step} {k : Nat}
structure Group where
  dead : List Nat
  instr : Step

structure Schedule where
  groups : List Group
  finalDead : List Nat

def addDead (d : Nat) : Schedule → Schedule
  | ⟨[],last⟩ => ⟨[],d :: last⟩
  | ⟨⟨ds,st⟩ :: tail,last⟩ => ⟨⟨d :: ds,st⟩ :: tail,last⟩

def schedule : List Step → Schedule
  | [] => ⟨[],[]⟩
  | .dead d :: tail => addDead d (schedule tail)
  | .mention _ :: tail => schedule tail
  | .live d :: tail =>
    let rest := schedule tail
    ⟨⟨[],.live d⟩ :: rest.groups,rest.finalDead⟩
  | .assign p v :: tail =>
    let rest := schedule tail
    ⟨⟨[],.assign p v⟩ :: rest.groups,rest.finalDead⟩

def release (mem : Heap) (d : Nat) := replace mem (.localSlot d) .vacant

def clear (mem : Heap) (ds : List Nat) := ds.foldl release mem

def perform (mem : Heap) (g : Group) := step (clear mem g.dead) g.instr

def run (mem : Heap) (plan : Schedule) : Option Heap := do
  let after ← plan.groups.foldlM perform mem
  return clear after plan.finalDead

theorem dead_run (d : Nat) (mem : Heap) (plan : Schedule) :
    run mem (addDead d plan) = run (release mem d) plan := by
  rcases plan with ⟨_|⟨⟨ds,st⟩,rest⟩,last⟩ <;> rfl

theorem dead_instructions (d : Nat) (plan : Schedule) :
    (addDead d plan).groups.map Group.instr = plan.groups.map Group.instr := by
  rcases plan with ⟨_|⟨⟨ds,st⟩,rest⟩,last⟩ <;> rfl
theorem instructions (xs : List Step) :
    (schedule xs).groups.map Group.instr = xs.filter kept := by
  induction xs with
  | nil => rfl
  | cons st rest ih =>
    cases st <;> simp only [schedule,dead_instructions,List.filter_cons,kept,
      ite_true,Bool.false_eq_true,ite_false,List.map_cons,ih]

theorem length (xs : List Step) :
    (schedule xs).groups.length = (xs.filter kept).length := by
  rw [← instructions,List.length_map]

theorem at_offset {g : Group} (h : (schedule xs).groups[k]? = some g) :
    (xs.filter kept)[k]? = some g.instr := by
  rw [← instructions,List.getElem?_map,h]
  rfl

theorem complete (mem : Heap) (xs : List Step) :
    run mem (schedule xs) = xs.foldlM step mem := by
  induction xs generalizing mem with
  | nil => rfl
  | cons st tail ih =>
    cases st with
    | dead d => rw [schedule,dead_run,ih]; rfl
    | mention => rw [schedule,ih]; rfl
    | live d =>
      rw [List.foldlM_cons,schedule]
      exact ih (release mem d)
    | assign dst rhs =>
      rw [List.foldlM_cons,schedule]
      unfold run
      rw [List.foldlM_cons]
      change (((step mem (.assign dst rhs)).bind _).bind _) = _
      cases result : step mem (.assign dst rhs) with
      | none => rfl
      | some t => exact ih t
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSchedule
