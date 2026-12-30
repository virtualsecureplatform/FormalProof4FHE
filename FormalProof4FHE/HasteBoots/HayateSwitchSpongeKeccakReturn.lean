module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakChi

@[expose] public section
/-! All 24 iterations, the final iterator test and return. Observation
reads the borrowed state from the frame of the actual return block. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Source.Code (Entry Path Total)
namespace Sponge
variable {W : Type}

namespace Keccak

def rounds (s : Matrix) (n : ℕ) := (constants.take n).foldl nextState s

theorem rounds_succ (s : Matrix) {j : ℕ} (h : j < 24) :
    rounds s (j+1) = nextState (rounds s j) (rc j) := by
  have h' : j < constants.length := h
  rw [rounds,List.take_succ_eq_append_getElem h',List.foldl_append,rc,
    List.getElem?_eq_getElem h']
  rfl

theorem lane_fold (s : Matrix) (l : Fin 8) (xs : List ℕ) :
    lane (xs.foldl nextState s) l = xs.foldl round (lane s l) := by
  induction xs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons,ih,lane_next,List.foldl_cons]

theorem lane_final (s : Matrix) (l : Fin 8) :
    lane (rounds s 24) l = f1600 (lane s l) := by
  rw [rounds,List.take_of_length_le length_constants.le,lane_fold]
  rfl

theorem tail_fold (s : Matrix) {q : ℕ} (h : 25 ≤ q) (xs : List ℕ) :
    xs.foldl nextState s q = s q := by
  induction xs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons,ih,nextState,partialState,ite_eq_right (Nat.not_lt.mpr h)]

def fuel := 2+(24*174+2)

def run (v : V Word) :=
  Code.mutate (machine truth) p fuel [Code.borrow p] v ()

theorem init (s : Matrix) : Path vm p (start s 0) 0 (start (rounds s 0) 0) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

attribute [local irreducible] Machine.run rounds

theorem path (s : Matrix) {n : ℕ} (hn : n ≤ 24) :
    Path vm p (start s 0) (n*174) (start (rounds s n) n) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact init s
  | succ j ih =>
    rw [Nat.succ_mul,rounds_succ s hn]
    exact Code.Path.trans (ih (by omega)) (iteration _ hn)

theorem all_rounds (s : Matrix) :
    Path vm p (start s 0) (24*174+2) (done (rounds s 24)) :=
  Code.Path.trans (path s (le_refl 24)) (exhausted _)

theorem run_eq (s : Matrix) :
    run (packed s) = some (.data 0 (fun _ => .empty),packed (rounds s 24),()) := by
  obtain ⟨b,h⟩ := Entry.restart (enter s)
  obtain ⟨m,w⟩ := Entry.restart (all_rounds s b)
  rw [run,truth_eq,← show vm = machine logic from rfl,Code.mutate,fuel,
    Code.invoke_add,h,w,observe]

theorem eval_eq (s : Matrix) :
    Code.eval (machine truth) p (fuel+1) (Code.external p [Code.borrow p] (packed s)) () =
      some (.data 0 (fun _ => .empty),()) :=
  Code.mutate_eval (run_eq s)

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
