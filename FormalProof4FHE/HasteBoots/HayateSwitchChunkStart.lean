module
public import FormalProof4FHE.HasteBoots.HayateSwitchChunkCalls

@[expose] public section
/-! Compute the block offset, split the input into exact rows and
pair each destination cell with the correct suffix of a source row. -/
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
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Chunk
variable {a : Setup} {j k : Fin 6} {d n : ℕ}

namespace Job
variable (q : Job)


theorem offset (ok : q.Fits) : (q.idx*256) % 2^64 = q.start :=
  Nat.mod_eq_of_lt ((Nat.le_add_right q.start q.size).trans ok.size |>.trans_lt ok.word)

def prepared : Frame :=
  ⟨8,[(5,.ptr owner),(6,.word q.start),(11,.iter q.rows (fun i => .custom (q.w i)) 0),
    (15,.iter q.rows (row q.k (fun i => .custom (q.src i))) 0)],q.partialSum 0 0⟩

theorem prepare (ok : q.Fits) : Path q.initial 4 q.prepared := by
  intro b
  let m := q.initial.before vm Code.foldRow b 3
  change Code.Entry.has _ (Code.resume 15 8 (if q.k = 0 then none else
    some (.iter (q.rows*q.k / q.k) (row q.k (fun i => .custom (q.src i))) 0,m)))
  rw [ite_eq_right ok.pos.ne',Nat.mul_div_cancel _ ok.pos]
  refine ⟨rfl,?_,rfl,?_,rfl,rfl,trivial⟩
  · exact q.start_zero.symm
  · exact congrArg Cell.word (q.offset ok)

theorem begin_rows (ok : q.Fits) :
    Path q.initial 7 (q.atRow 0 (q.partialSum 0 0)) := by
  refine (q.prepare ok).trans (k := 3) fun _ => ⟨rfl,rfl,rfl,rfl,?_,trivial⟩
  change Cell.iter (min q.rows q.rows) q.item 0 = _
  rw [min_self]

variable (r : ℕ)

def moreRows := q.atRow (r+1) (q.partialSum r 0) 15 [(21,.present (q.item r))]

def suffixReady := q.atRow (r+1) (q.partialSum r 0) 22
  [(25,.custom (q.w r)),(29,.iter q.size atPtr 0),(32,arr (q.k-q.start)
    (fun i => q.src (q.pos r i)))]

theorem more (h : r < q.rows) :
    Path (q.atRow r (q.partialSum r 0)) 1 (q.moreRows r) := by
  intro b
  let m := (q.atRow r (q.partialSum r 0)).before vm Code.foldRow b 0
  change Code.Entry.has _ (Code.resume 21 15 (if r < q.rows then
    some (.present (q.item r),m.write 20 (.iter q.rows q.item (r+1)))
    else some (.absent,m)))
  rw [ite_eq_left h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem suffix_path (ok : q.Fits) :
    Path (q.moreRows r) 3 (q.suffixReady r) := by
  intro b
  let m := (q.moreRows r).before vm Code.foldRow b 2
  change Code.Entry.has _ (Code.resume 32 22
    ((if q.start ≤ q.k then some (arr (q.k-q.start) (fun i => q.src (q.pos r i)))
       else none).map (·,m)))
  rw [ite_eq_left ((Nat.le_add_right q.start q.size).trans ok.size)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem begin_inner (ok : q.Fits) (h : r < q.rows) :
    Path (q.atRow r (q.partialSum r 0)) 7 (q.atCol r 0 (q.partialSum r 0)) := by
  refine ((q.more r h).trans (q.suffix_path r ok)).trans (k := 3)
    fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  have le := ok.size
  change Cell.iter (min q.size (q.k-q.start)) (q.pair r) 0 = _
  rw [min_eq_left (show q.size ≤ q.k - q.start by omega)]

end Job

end Chunk

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
