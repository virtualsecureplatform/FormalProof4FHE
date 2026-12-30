module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifStageFew

@[expose] public section
/-! Exit from the staged loop with at least two chunks. The
serial callback runs on the exact partition of the allocated vector.
The result includes the returned vector's original length. -/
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
open Parallel (Padded Zeros Limits bulk dense sparse serial tiles)

namespace Top


namespace Exit

variable (d c a t : ℕ) (v : Row)

def entry := state (c*2^d) (2^d) a t t (generator d) v

def after : Frame Row :=
  ⟨32,[(2,.word (c*2^d)),(17,slice 0 (c*2^d)),(28,.word (2^d)),(29,base (generator d))],v⟩

def parallel : Frame Row :=
  ⟨35,(after d c v).live,v⟩

def prepared : Frame Row :=
  ⟨43,[(17,slice 0 (c*2^d)),(29,base (generator d)),(148,desc c (2^d))],v⟩

def finish (n : ℕ) (z : Row) : Frame Row :=
  ⟨49,[(17,slice 0 n)],z⟩

theorem stop : Path (entry d c a t v) 2 (after d c v) := by
  intro b
  let m := (entry d c a t v).before (vm ops) body b 0
  have e : (vm ops).run body ((entry d c a t v).start b) 1 =
      Code.resume 36 29 (if t < t then
        some (.present (.word t),m.write 35 (.iter t Cell.word (t+1)))
      else some (.absent,m)) := rfl
  rw [show (2 : ℕ) = 1+1 from rfl,Machine.run_add,e,ite_eq_right (lt_irrefl t)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem split (many : 1 < c) : Path (after d c v) 1 (parallel d c v) := by
  intro b
  let m := (after d c v).before (vm ops) body b 0
  have lt : 2^d < c*2^d := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right many (show 0 < 2^d by positivity)
  change Code.Entry.has _ (.atBlock (if decide (2^d < c*2^d) then 35 else 36) m)
  rw [decide_eq_true lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem chunks : Path (parallel d c v) 2 (prepared d c v) := by
  intro b
  let m := (parallel d c v).before (vm ops) body b 1
  change Code.Entry.has _ (Code.resume 148 43 ((group (c*2^d) (2^d)).map (·,m)))
  rw [group,ite_eq_right (show (2^d : ℕ) ≠ 0 by positivity),
    Nat.mul_div_cancel _ (by positivity)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem serial_step {z : Row}
    (h : bulk (2^d) c (serial (2^d) (generator d)) v = some z) :
    Path (prepared d c v) 1 (finish (c*2^d) z) := by
  intro b
  let m := (prepared d c v).before (vm ops) body b 0
  change Code.Entry.has _ (Code.resume 147 49
    ((bulk (2^d) c (serial (2^d) (generator d)) v).map
      (fun u => (.absent,{m with state := u}))))
  rw [h]
  exact ⟨rfl,rfl,rfl,trivial⟩

def post (x : V) (z : Row) := x = slice 0 (c*2^d) ∧ Complete d c (generator d) v z

theorem output {z : Row} (done : Complete d c (generator d) v z) :
    Total (finish (c*2^d) z) 2 (post d c v) :=
  Code.Total.returned (v := slice 0 (c*2^d)) (s := z) (fun _ => rfl) ⟨rfl,done⟩

attribute [local irreducible] Machine.run

theorem run (many : 1 < c) (lo : 5 ≤ d) (hi : d ≤ 20) :
    Total (entry d c a t v) 8 (post d c v) := by
  obtain ⟨z,h,r⟩ := Parallel.bulk_serial c lo hi v
  have path := (((stop d c a t v).trans (split d c v many)).trans
    (chunks d c v)).trans (serial_step d c v h)
  exact (output d c v r).after path le_rfl

end Exit

end Top

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
