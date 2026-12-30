module
public import FormalProof4FHE.HasteBoots.HayateSwitchNativeWords

@[expose] public section
/-! Run the in-place canonicalization loop with the input slice
outside the stack frame. The invariant fixes both the updated prefix
and every word still waiting to be read. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Native
open NativeFields NativeFieldRepresentation
open NativeGoldSolinas (Word canonical raw)
open Source.Code (Entry Path Total)

variable (n : ℕ) (x : Seq) (i : ℕ)

def frame (pc : ℕ) (extra : Live Data := []) : Frame :=
  ⟨pc,[(1,Code.borrow body),(2,.word i),(17,array n (partialRow x i))] ++ extra,()⟩

def head := frame n x i 1
def checked := frame n x i 7 [(9,.word i)]
def converted := frame n x i 9 [(7,field (raw (canonical (x i))))]
def writing := frame n x i 11 [(7,field (raw (canonical (x i)))),(13,.word i)]

abbrev PathTo := Path chunkVM body

theorem enter : (head n x 0).has (Code.invoke chunkVM body 1
    (Code.external body [Code.borrow body] (array n x)) ()) := by
  refine ⟨rfl,rfl,rfl,rfl,?_,trivial⟩
  change array n x = array n (partialRow x 0)
  rw [initial]

theorem bound (lt : i < n) : PathTo (head n x i) 3 (checked n x i) := by
  intro b
  let e := head n x i
  let m := e.before chunkVM body b 1
  have step : chunkVM.run body (e.start b) 2 =
      Progress.atBlock (if decide (i < n) then 4 else 5) m := rfl
  rw [show 3 = 2+1 from rfl,Machine.run_add,step,decide_eq_true lt,ite_eq_left rfl]
  let k := (Code.Entry.mk 4 [] () : Frame).before chunkVM body m.slots 0
  change Entry.has _ (if decide (i < n) = true then .atBlock 7 k else .stopped)
  rw [decide_eq_true lt,ite_eq_left rfl]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem convert (lt : i < n) : PathTo (checked n x i) 1 (converted n x i) := by
  intro b
  let m := (checked n x i).before chunkVM body b 0
  change Entry.has _ (Code.resume 7 9 ((cast
    (if i < n then cells (partialRow x i) i else .empty)).map (·,m)))
  rw [ite_eq_left lt,cells,current,cast_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem check_write (lt : i < n) : PathTo (converted n x i) 1 (writing n x i) := by
  intro b
  let m := (converted n x i).before chunkVM body b 0
  change Entry.has _ (if decide (i < n) = true then .atBlock 11 m else .stopped)
  rw [decide_eq_true lt,ite_eq_left rfl]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem write (lt : i < n) (fit : n < 2^64) :
    PathTo (writing n x i) 1 (head n x (i+1)) := by
  intro b
  refine ⟨rfl,rfl,rfl,?_,?_,trivial⟩
  · change Cell.word ((i+1) % 2^64) = (Cell.word (i+1) : V)
    rw [Nat.mod_eq_of_lt (show i+1 < 2^64 by omega)]
  · exact update x lt

theorem step (lt : i < n) (fit : n < 2^64) : PathTo (head n x i) 6 (head n x (i+1)) :=
  (((bound n x i lt).trans (convert n x i lt)).trans (check_write n x i lt)).trans
    (write n x i lt fit)

theorem loop (le : i ≤ n) (fit : n < 2^64) :
    PathTo (head n x 0) (6*i) (head n x i) := by
  induction i with
  | zero => exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.mul_succ]
    exact (ih (by omega)).trans (step n x i le fit)

theorem chunk_eq (fit : n < 2^64) :
    chunk n (array n x) = some (.absent,array n (partialRow x n),()) := by
  obtain ⟨b,h⟩ := Entry.restart (enter n x)
  obtain ⟨c,u⟩ := Entry.restart (loop n x n le_rfl fit b)
  rw [chunk,Code.mutate,Code.invoke_add,h,Machine.run_add,u]
  let e := head n x n
  let m := e.before chunkVM body c 1
  have done : chunkVM.run body (e.start c) 2 =
      Progress.atBlock (if decide (n < n) then 4 else 5) m := rfl
  rw [done,decide_eq_false (lt_irrefl n)]
  rfl

end Native
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
