module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifDense

@[expose] public section
/-! The dense closure saves both operands, writes the sum, then
writes the twiddled difference. At return all lanes have been visited
exactly once. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open Finset

namespace Dif
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open ConcreteNTTBitReverse (word)
open HayateKeyTransform (low highPart dif evaluation)
open WhirBooleanRows (join)
open Buffers

namespace Parallel

namespace Dense

variable (q : Job) (i : ℕ)

def toLeft := frame q i 20
  [(18,.word i),(19,base (q.l i)),(24,base (q.r i)),(29,base (left q i)),(32,.word i)]
def diff := frame q i 22 [(18,.word i),(37,base (q.l i - q.r i))] (i+1)
def product := frame q i 24 [(18,.word i),(36,base (right q i))] (i+1)
def toRight := frame q i 26 [(36,base (right q i)),(41,.word i)] (i+1)

theorem check_sum (lt : i < q.h) : Path (sum q i) 1 (toLeft q i) := by
  intro b
  let m := (sum q i).before vm body b 0
  change Code.Entry.has _ (guard m (i < q.h) 20)
  rw [guard_ok _ lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem write_sum (lt : i < q.h) : Path (toLeft q i) 1 (diff q i) := by
  intro b
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,trivial⟩
  exact overwrite i lt _ _

theorem multiply : Path (diff q i) 1 (product q i) :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem check_product (lt : i < q.h) : Path (product q i) 1 (toRight q i) := by
  intro b
  let m := (product q i).before vm body b 0
  change Code.Entry.has _ (guard m (i < q.h) 26)
  rw [guard_ok _ lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem write_product (lt : i < q.h) : Path (toRight q i) 2 (head q (i+1)) := by
  intro b
  unfold head live
  rw [pow_succ]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  exact overwrite i lt _ _

theorem step (lt : i < q.h) : Path (head q i) 11 (head q (i+1)) := by
  have start := (((advance q i lt).trans (check_left q i lt)).trans
    (check_right q i lt)).trans (add q i lt)
  have store := (((check_sum q i lt).trans (write_sum q i lt)).trans
    (multiply q i)).trans (check_product q i lt)
  exact (start.trans store).trans (write_product q i lt)

theorem loop (le : i ≤ q.h) : Path (head q 0) (i*11) (head q i) := by
  induction i with
  | zero => intro b; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.succ_mul]
    exact (ih (by omega)).trans (step q i le)

def finalL := patch q.h q.l (left q)
def finalR := patch q.h q.r (right q)

def invoke := Buffers.invoke (sourceMachine body Exponent.power) body (4+(q.h*11+2))
  (args q) (vec q.h q.l) (vec q.h q.r) ()

def run : Option (Row × Row) := do
  let (_,.vector _ l,.vector _ r,_) ← invoke q | none
  pure (read l,read r)

theorem invoke_eq :
    invoke q = some (.absent,vec q.h (finalL q),vec q.h (finalR q),()) := by
  obtain ⟨b,h⟩ := Code.Entry.restart (enter q)
  obtain ⟨c,u⟩ := Code.Entry.restart (loop q _ le_rfl b)
  rw [invoke,sourceMachine_eq]
  change Buffers.both vm _ (vm.run body (initial q) (4+(q.h*11+2))) = _
  rw [Machine.run_add,h,Machine.run_add,u]
  let m := (head q q.h).before vm body c 0
  have e : vm.run body ((head q q.h).start c) 1 =
      Code.resume 14 9 (if q.h < q.h then
        some (.present (.word q.h),m.write 13 (.iter q.h Cell.word (q.h+1)))
      else some (.absent,m)) := rfl
  rw [show (2 : ℕ) = 1+1 from rfl,Machine.run_add,e,ite_eq_right (lt_irrefl q.h)]
  rfl

theorem run_eq : run q = some (finalL q,finalR q) := by
  rw [run,invoke_eq]
  rfl

end Dense

end Parallel

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
