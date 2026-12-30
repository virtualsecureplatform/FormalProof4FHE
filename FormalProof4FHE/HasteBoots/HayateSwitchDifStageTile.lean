module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifStageBulk

@[expose] public section
/-! The small chunk-count path. Preserve the two slice addresses
through the split and check both prefix bounds before forming the
zipped parallel iterator. -/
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

namespace Round

variable (q : Round) (v : Row) (i : ℕ)

def fewPath := q.frame v 46 [(47,.word q.a)]
def chunks (j : ℕ) : V := .iter q.c (Sweep.item 0 q.len) j
def chunked := q.frame v 56 [(47,.word q.a),(65,q.chunks 0)]
def pending := done q.len (layer q.h q.w) v i
def current := q.frame (q.pending v i) 64 [(47,.word q.a),(70,q.chunks i)]

theorem begin_chunks (pos : 0 < q.h) : Path (q.fewPath v) 4 (q.current v 0) := by
  have init : Path (q.fewPath v) 2 (q.chunked v) := by
    intro b
    let m := (q.fewPath v).before (vm ops) body b 1
    change Code.Entry.has _ (Code.resume 65 56 ((Sweep.chunks 0 q.total q.len).map (·,m)))
    rw [Sweep.chunks,ite_eq_right (show q.len ≠ 0 by unfold len; omega),q.divides pos]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  refine init.trans (k := 2) ?_
  intro b
  rw [current,pending,done,zero_mul,patch_zero]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def here (pc : ℕ) (xs : Live Data) :=
  q.frame (q.pending v i) pc (xs ++ [(47,.word q.a),(70,q.chunks (i+1))])

def addr := i*q.len

def taking := q.here v i 72 [(71,.present (slice (q.addr i) q.len))]
def divided := q.here v i 75
  [(78,.pair (slice (q.addr i) q.h) (slice (q.addr i+q.h) q.h))]
def left := q.here v i 77 [(77,slice (q.addr i+q.h) q.h),(86,slice (q.addr i) q.a)]

def tileDesc (p n : ℕ) := Cell.pair (slice p n) (.word 2048)
def right := q.here v i 81
  [(84,tileDesc (q.addr i) q.a),(92,slice (q.addr i+q.h) q.a)]

theorem take_chunk (lt : i < q.c) : Path (q.current v i) 2 (q.taking v i) := by
  intro b
  let m := (q.current v i).before (vm ops) body b 0
  have e : (vm ops).run body ((q.current v i).start b) 1 =
      Code.resume 71 68 (if i < q.c then
        some (.present (Sweep.item 0 q.len i),m.write 70 (q.chunks (i+1)))
      else some (.absent,m)) := rfl
  rw [show (2 : ℕ) = 1+1 from rfl,Machine.run_add,e,ite_eq_left lt,Sweep.item,zero_add]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem split : Path (q.taking v i) 1 (q.divided v i) := by
  intro b
  let m := (q.taking v i).before (vm ops) body b 0
  change Code.Entry.has _ (Code.resume 78 75
    ((Sweep.split (q.addr i) (q.h+q.h) q.h).map (·,m)))
  rw [Sweep.split_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem bound (p : ℕ) (le : q.a ≤ q.h) :
    Base.bound (slice p q.h) q.a = some (slice p q.a) := by
  simp [Base.bound,slice,le]

theorem prefix_l (le : q.a ≤ q.h) : Path (q.divided v i) 1 (q.left v i) := by
  intro b
  let m := (q.divided v i).before (vm ops) body b 0
  change Code.Entry.has _ (Code.resume 86 77 ((Base.bound (slice (q.addr i) q.h) q.a).map (·,m)))
  rw [q.bound _ le]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem prefix_r (le : q.a ≤ q.h) : Path (q.left v i) 2 (q.right v i) := by
  intro b
  let m := (q.left v i).before (vm ops) body b 1
  change Code.Entry.has _ (Code.resume 92 81
    ((Base.bound (slice (q.addr i+q.h) q.h) q.a).map (·,m)))
  rw [q.bound _ le]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Round

end Top

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
