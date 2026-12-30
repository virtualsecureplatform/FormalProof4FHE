module
public import FormalProof4FHE.HasteBoots.HayateSwitchChunkStart

@[expose] public section
/-! In-place multiply-add for every live cell. After the last
iteration the whole block advances to the next input row. -/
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
variable (r i : ℕ)

def current := q.atCol r i (q.partialSum r i)
def got := q.atCol r (i+1) (q.partialSum r i) 29 [(37,.present (q.pair r i))]

theorem read (h : i < q.size) : Path (q.current r i) 1 (q.got r i) := by
  intro b
  let m := (q.current r i).before vm Code.foldRow b 0
  change Code.Entry.has _ (Code.resume 37 29 (if i < q.size then
    some (.present (q.pair r i),m.write 36 (.iter q.size (q.pair r) (i+1)))
    else some (.absent,m)))
  rw [ite_eq_left h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem write (h : i < q.size) : Path (q.got r i) 4 (q.current r (i+1)) := by
  let e := q.atCol r (i+1) (q.partialSum r (i+1)) 35
  have step : Path (q.got r i) 3 e := by
    intro b
    let m := (q.got r i).before vm Code.foldRow b 2
    change Code.Entry.has _ (Code.resume 43 35 (if owner = owner ∧ i < q.size then
      some (.empty,{m with state := add (q.partialSum r i) i (q.term r i)}) else none))
    rw [ite_eq_left ⟨rfl,h⟩,add_eq q r i h]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact step.trans (k := 1) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem columns (le : i ≤ q.size) : Path (q.current r 0) (5*i) (q.current r i) := by
  induction i with
  | zero => exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.mul_succ]
    exact (ih (Nat.le_of_succ_le le)).trans ((q.read r i le).trans (q.write r i le))

theorem last_column :
    Path (q.current r q.size) 3 (q.atRow (r+1) (q.partialSum (r+1) 0)) := by
  let e := q.atCol r q.size (q.partialSum r q.size) 29 [(37,.absent)]
  have step : Path (q.current r q.size) 1 e := by
    intro b
    let m := (q.current r q.size).before vm Code.foldRow b 0
    let n := q.size
    change Code.Entry.has _ (Code.resume 37 29 (if n < n then
      some (.present (q.pair r n),m.write 36 (.iter n (q.pair r) (n+1)))
      else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact step.trans (k := 2) fun _ => ⟨rfl,q.advance r,rfl,rfl,rfl,trivial⟩

def cost := 7+5*q.size+3

theorem rows_path (ok : q.Fits) (le : r ≤ q.rows) :
    Path q.initial (7+q.cost*r) (q.atRow r (q.partialSum r 0)) := by
  induction r with
  | zero => exact q.begin_rows ok
  | succ r ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (ih (Nat.le_of_succ_le le)).trans
      (((q.begin_inner r ok le).trans (q.columns r _ le_rfl)).trans (q.last_column r))

theorem return_path : Code.Total vm Code.foldRow (q.atRow q.rows (q.partialSum q.rows 0)) 3
    (fun _ t => t = q.partialSum q.rows 0) := by
  let e := q.atRow q.rows (q.partialSum q.rows 0) 15 [(21,.absent)]
  have step : Path (q.atRow q.rows (q.partialSum q.rows 0)) 1 e := by
    intro b
    let n := q.rows
    let m := (q.atRow n (q.partialSum n 0)).before vm Code.foldRow b 0
    change Code.Entry.has _ (Code.resume 21 15 (if n < n then
      some (.present (q.item n),m.write 20 (.iter n q.item (n+1))) else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  refine Code.Total.after (k := 2) ?_ step le_rfl
  intro b
  exact ⟨(e.before vm Code.foldRow b 1).slots 0,q.partialSum q.rows 0,rfl,rfl⟩

def apply (cap arg : V) (b : Buffer) :=
  let n := match cap.field 1 with | .vector n _ => n | _ => 0
  (Code.eval sourceVM Code.foldRow (7+(7+5*b.len+3)*n+3) [cap,arg] b).map Prod.snd

theorem apply_eq (ok : q.Fits) :
    apply q.cap q.arg ⟨q.size,fun _ => 0⟩ = some (q.partialSum q.rows 0) := by
  have done := q.return_path.after (q.rows_path _ ok le_rfl) le_rfl
  obtain ⟨v,h,run,hv⟩ := done.use (o := .atBlock 0
    (Code.args [q.cap,q.arg] ⟨q.size,fun _ => 0⟩)) ⟨rfl,rfl,rfl,rfl,trivial⟩
  change (Code.eval sourceVM Code.foldRow (7+q.cost*q.rows+3)
    [q.cap,q.arg] ⟨q.size,fun _ => 0⟩).map Prod.snd = _
  rw [sourceVM_eq]
  unfold Code.eval Code.invoke
  rw [run,hv]
  rfl

end Job

end Chunk

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
