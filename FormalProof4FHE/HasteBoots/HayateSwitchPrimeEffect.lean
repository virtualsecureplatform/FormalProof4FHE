module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeCell

@[expose] public section
/-! Observe both the result and the caller's borrowed storage at
a normal return. These effects compose across the recursive calls. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

abbrev Effect := List V → V → Option (V × V)

def writes (vm : VM) (p : Body) (xs : List V) (a : V) (r : V × V) :=
  ∃ n, Code.mutate vm p n xs a () = some (r.1,r.2,())

/-- A finite execution of the actual body must reach a return block.
In particular this does not manufacture an output on exhaustion of a
fuel bound. -/
def invoke (vm : VM) (p : Body) : Effect := fun xs a =>
  if h : ∃ r, writes vm p xs a r then some (Classical.choose h) else none

variable {vm : VM} {p : Body} {xs : List V} {a : V} {r t : V × V}

theorem unique_step {i j : ℕ} (le : i ≤ j)
    (h : Code.mutate vm p i xs a () = some (r.1,r.2,()))
    (g : Code.mutate vm p j xs a () = some (t.1,t.2,())) : i = j := by
  by_contra ne
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
  have z := Code.eval_iff.mp (Code.mutate_eval h)
  rw [Code.mutate,e,Code.invoke_add,z,Machine.returned] at g
  cases g

theorem writes.unique (h : writes vm p xs a r) (g : writes vm p xs a t) : r = t := by
  obtain ⟨i,u⟩ := h
  obtain ⟨j,v⟩ := g
  have eq := (le_total i j).elim (fun e => unique_step e u v)
    (fun e => (unique_step e v u).symm)
  subst j
  rw [u] at v
  simp at v
  exact Prod.ext v.1 v.2

theorem invoke_eq (h : writes vm p xs a r) : invoke vm p xs a = some r := by
  have ex : ∃ t, writes vm p xs a t := ⟨r,h⟩
  rw [invoke,dite_eq_left ex,(Classical.choose_spec ex).unique h]

theorem invoke_iff : invoke vm p xs a = some r ↔ writes vm p xs a r := by
  refine ⟨?_,invoke_eq⟩
  unfold invoke
  split
  · intro eq
    cases eq
    exact Classical.choose_spec _
  · simp

def DoneAt (vm : VM) (p : Body) (e : Frame) (r : V × V) :=
  ∀ b, ∃ n, Code.observe vm p (vm.run p (e.start b) n) = some (r.1,r.2,())

variable {e f : Frame} {n : ℕ}

theorem DoneAt.after (ok : DoneAt vm p f r) (pre : Path vm p e n f) :
    DoneAt vm p e r := by
  intro b
  obtain ⟨c,w⟩ := Entry.restart (pre b)
  obtain ⟨k,u⟩ := ok c
  exact ⟨n+k,by rw [Machine.run_add,w,u]⟩

theorem DoneAt.finish (ok : DoneAt vm p e r)
    (pre : e.has (Code.invoke vm p n (Code.external p xs a) ())) :
    invoke vm p xs a = some r := by
  obtain ⟨c,w⟩ := Entry.restart pre
  obtain ⟨k,u⟩ := ok c
  exact invoke_eq ⟨n+k,by rw [Code.mutate,Code.invoke_add,w,u]⟩

def callAt (slot : ℕ) (op : Effect) (xs : List V) (m : M) : Reply Data Unit :=
  (op xs (m.slots slot)).map fun r => (r.1,m.write slot r.2)

def unit : V := .data 0 (fun _ => .empty)

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
