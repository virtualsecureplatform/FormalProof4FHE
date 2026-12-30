module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifChunks

@[expose] public section
/-! The extracted iterator reaches the exact number of chunks and
returns the buffer of one complete in-place DIF pass. -/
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

namespace Sweep

namespace Stage

variable (q : Stage) (a : Row) (j : ℕ)

def pairAt (p : ℕ) : V := .pair (slice p q.h) (slice (p+q.h) q.h)
def halves := q.frame (q.next a j) 40
  [(64,q.iter (j+1)),(72,q.pairAt (j*(q.h+q.h)))]

theorem divided : Path (q.advancing a j) 1 (q.halves a j) := by
  intro b
  let m := (q.advancing a j).before (vm action) Code.difVisitCall b 0
  change Code.Entry.has _ (Code.resume 72 40
    ((split (j*(q.h+q.h)) (q.h+q.h) q.h).map (·,m)))
  rw [split_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem updated : Path (q.halves a j) 3 (q.state a (j+1)) := by
  intro b
  let m := (q.halves a j).before (vm action) Code.difVisitCall b 1
  let p := j*(q.h+q.h)
  have run : (vm action).run Code.difVisitCall ((q.halves a j).start b) 2 =
      Code.resume 75 48 ((action (slice p q.h) (slice (p+q.h) q.h) q.tw q.s
        (q.next a j)).map (fun u => (.absent,{m with state := u}))) := rfl
  rw [show (3 : ℕ) = 2+1 from rfl,Machine.run_add,run,q.action_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem step (lt : j < q.s) : Path (q.state a j) 6 (q.state a (j+1)) :=
  ((q.advance a j lt).trans (q.divided a j)).trans (q.updated a j)

theorem loop (le : j ≤ q.s) : Path (q.state a 0) (j*6) (q.state a j) := by
  induction j with
  | zero => intro b; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ j ih =>
    rw [Nat.succ_mul]
    exact (ih (by omega)).trans (q.step a j le)

theorem finish (b : Bank Data) :
    (vm action).run Code.difVisitCall ((q.state a q.s).start b) 4 =
      .returned .absent (q.next a q.s) := by
  let m := (q.state a q.s).before (vm action) Code.difVisitCall b 0
  have e : (vm action).run Code.difVisitCall ((q.state a q.s).start b) 1 =
      Code.resume 65 30 (if q.s < q.s then
        some (.present (item 0 (q.h+q.h) q.s),m.write 64 (q.iter (q.s+1)))
      else some (.absent,m)) := rfl
  rw [show (4 : ℕ) = 1+3 from rfl,Machine.run_add,e,ite_eq_right (lt_irrefl q.s)]
  rfl

end Stage

def visit (cap : V) (n h s : ℕ) (v : Row) :=
  Code.eval (vm action) Code.difVisitCall (7+(s*6+4))
    [cap,triple (.word n) (.word h) (.word s)] v

theorem Stage.visit_eq (q : Stage) (v : Row) :
    visit q.env (q.h+q.h) q.h q.s v = some (.absent,q.next v q.s) := by
  obtain ⟨b,h⟩ := Code.Entry.restart (q.ready v)
  obtain ⟨c,hc⟩ := Code.Entry.restart (q.loop v q.s le_rfl b)
  change Code.eval _ _ _ q.args _ = _
  rw [Code.eval,Code.invoke_add _ _ 7 _ _ _,h,Machine.run_add,hc,q.finish]

end Sweep

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
