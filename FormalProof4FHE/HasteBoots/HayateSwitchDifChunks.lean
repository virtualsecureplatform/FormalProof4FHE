module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifSweep

@[expose] public section
/-! Enter the sequential chunks_exact_mut branch of the WHIR
32-point callback. The iterator length derived by integer division
agrees with the stride passed to the closure. -/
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

def env := capture 32 (slice 0 32) q.tw .absent
def args := [q.env,triple (.word (q.h+q.h)) (.word q.h) (.word q.s)]

def frame (a : Row) (pc : ℕ) (extra : Live Data := []) : Frame Row :=
  ⟨pc,extra ++ [(1,q.env),(3,.word (q.h+q.h)),(4,.word q.h),(5,.word q.s)],a⟩

def chosen := q.frame a 2 [(8,.pair (.flag false) (.word q.h))]

theorem enter : (q.chosen a).has (Code.invoke (vm action) Code.difVisitCall 1 q.args a) := by
  let m := Code.before (vm action) Code.difVisitCall 0 q.args a
  change Code.Entry.has _ (Code.resume 8 2 ((partition 32 q.h q.s).map (·,m)))
  rw [q.choose]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

abbrev Path := Code.Path (vm action) Code.difVisitCall

theorem sequential : Path (q.chosen a) 2 (q.frame a 8) := by
  intro b
  let m := (q.chosen a).before (vm action) Code.difVisitCall b 1
  change Code.Entry.has _ (.atBlock (if decide (q.h < q.h) then 7 else 8) m)
  rw [decide_eq_false (lt_irrefl q.h)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def iter (i : ℕ) : V := .iter q.s (item 0 (q.h+q.h)) i
def prepared := q.frame a 20 [(59,q.iter 0)]

theorem chunks_exact : chunks 0 32 (q.h+q.h) = some (q.iter 0) := by
  have h := q.bounds
  rw [chunks,ite_eq_right (by omega),q.count]
  rfl

theorem allocate : Path (q.frame a 8) 2 (q.prepared a) := by
  intro b
  let m := (q.frame a 8).before (vm action) Code.difVisitCall b 1
  change Code.Entry.has _ (Code.resume 59 20 ((chunks 0 32 (q.h+q.h)).map (·,m)))
  rw [q.chunks_exact]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def state := q.frame (q.next a j) 26 [(64,q.iter j)]

theorem start : Path (q.frame a 8) 4 (q.state a 0) := by
  refine Code.Path.trans (q.allocate a) (k := 2) ?_
  intro b
  rw [state,next,done,zero_mul,patch_zero]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem ready : (q.state a 0).has (Code.invoke (vm action) Code.difVisitCall 7 q.args a) := by
  obtain ⟨b,h⟩ := Code.Entry.restart (q.enter a)
  rw [Code.invoke_add _ _ 1 6,h]
  exact ((q.sequential a).trans (q.start a)) b

def advancing := q.frame (q.next a j) 35
  [(64,q.iter (j+1)),(65,.present (slice (j*(q.h+q.h)) (q.h+q.h)))]

theorem advance (lt : j < q.s) : Path (q.state a j) 2 (q.advancing a j) := by
  intro b
  let m := (q.state a j).before (vm action) Code.difVisitCall b 0
  have e : (vm action).run Code.difVisitCall ((q.state a j).start b) 1 =
      Code.resume 65 30 (if j < q.s then
        some (.present (item 0 (q.h+q.h) j),m.write 64 (q.iter (j+1)))
      else some (.absent,m)) := rfl
  rw [show (2 : ℕ) = 1+1 from rfl,Machine.run_add,e,ite_eq_left lt,item,Nat.zero_add]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Stage

end Sweep

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
