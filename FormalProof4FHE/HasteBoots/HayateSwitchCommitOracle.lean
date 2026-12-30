module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitLeafParallel
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitGenerate

@[expose] public section
/-! The extracted Oracle::commit takes its column count from the
first encoded lane. It checks divisibility by eight before allocating
leaves, captures the matrix twice, and passes both environments to
the parallel iterator. -/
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
open Wire.Replay.Honest (root input)
open Source.Code (Entry Path Total)
namespace Commit

namespace Oracle
open Leaf (Parallel inputs leaves parallel)

abbrev Generate := V → V → Option V
abbrev p := Code.commitOracle

def fill (f : Parallel) (k : ℕ) (a b : V) (m : Leaf.Mem) : Leaf.Answer := do
  let .vector n old := m.slots k | none
  (f a b n old).map fun r => (.empty,m.write k r)

def program (f : Parallel) (gen : Generate) : VM :=
  ⟨globals,fun id xs m =>
    match id,xs with
    | 117,[.vector w g,.word r] => (Leaf.atIndex w g r).map (·,m)
    | 118,[.vector n _] => some (.word n,m)
    | 119,[] => pad.map (·,m)
    | 120,[v,.word n] => some (.vector n (fun _ => v),m)
    | 121,[v] | 126,[v] => some (v,m)
    | 122,[.ptr k,.word 8] => some (.ptr k,m)
    | 123,[v] => some (.present v,m)
    | 124,[it,a,b] => do
      let .data 1 args := it | none
      let .ptr k := args 0 | none
      fill f k (a.field 0) (b.field 0) m
    | 125,[] => Tree.new.map (·,m)
    | 127,[.ptr k,v] => (gen (m.slots k) v).map fun r => (.empty,m.write k r)
    | _,_ => none⟩

def commit (f : Parallel) (gen : Generate) (v : V) :=
  (Code.evaluate (program f gen) p 15 [v]).map fun r => Cell.pair (r.field 0) (r.field 1)

def read (v row : V) : Frame := ⟨2,[(1,v),(4,row)],()⟩
def accepted (v : V) (n : ℕ) : Frame := ⟨8,[(1,v),(2,.word n)],()⟩
def ready (v : V) (n : ℕ) : Frame :=
  ⟨16,[(1,v),(24,.vector n (fun _ => zeros)),(28,.present (.ptr 24))],()⟩
def hashed (v ds : V) : Frame := ⟨17,[(1,v),(24,ds)],()⟩

variable (f : Parallel) (gen : Generate) {n w : ℕ} {c : ℕ → Column w}

theorem first (v : Leaf.Valid n c) :
    (read (inputs n c) (array n (fun j => Rows.word (c j ⟨0,v.count⟩)))).has
      (Code.invoke (program f gen) p 1 [inputs n c] ()) := by
  let m := Code.before (program f gen) p 0 [inputs n c] ()
  change (read _ _).has (Code.resume 4 2 ((Leaf.atIndex w (Rows.matrix n c) 0).map (·,m)))
  rw [Leaf.atIndex,ite_eq_left v.count,Rows.matrix_eq n c v.count]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem checked (v : V) (g : Store) (align : 8 ∣ n) :
    Path (program f gen) p (read v (.vector n g)) 3 (accepted v n) := by
  intro b
  let m := (read v (.vector n g)).before (program f gen) p b 2
  change (accepted v n).has (.atBlock (if decide (n%8 = 0) then 8 else 9) m)
  rw [decide_eq_true (Nat.mod_eq_zero_of_dvd align)]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem prepared (v : V) (n : ℕ) :
    Path (program f gen) p (accepted v n) 5 (ready v n) := by
  intro b
  let m := (accepted v n).before (program f gen) p b 0
  have step : (program f gen).run p ((accepted v n).start b) 1 =
      Code.resume 25 10 (pad.map (·,m)) := rfl
  rw [pad_eq] at step
  rw [show 5 = 1+4 from rfl,Machine.run_add,step]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem filled (v : V) {ds : V} (eq : f v v n (fun _ => zeros) = some ds) :
    Path (program f gen) p (ready v n) 1 (hashed v ds) := by
  intro b
  let m := (ready v n).before (program f gen) p b 0
  change (hashed v ds).has (Code.resume 27 17
    ((f v v n (fun _ => zeros)).map fun r => (.empty,m.write 24 r)))
  rw [eq]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

end Oracle

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
