module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitOracle

@[expose] public section
/-! The release Oracle constructor returns the generated tree together
with the same encoded rows passed to the parallel leaf computation.
The result pins the size, depth, root and the complete flat layout. -/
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
open Leaf (Parallel Valid inputs leaves parallel)

def building (v ds : V) : Frame :=
  ⟨20,[(1,v),(37,Tree.fresh),(39,.ptr 37),(41,ds)],()⟩

def built (v tree : V) : Frame := ⟨22,[(1,v),(37,tree)],()⟩

variable (f : Parallel) (gen : Generate)

theorem allocate (v : V) (n : ℕ) (g : Store) :
    Path (program f gen) p (hashed v (.vector n g)) 2 (building v (.vector n g)) := by
  intro b
  let m := (hashed v (.vector n g)).before (program f gen) p b 0
  have step : (program f gen).run p ((hashed v (.vector n g)).start b) 1 =
      Code.resume 37 18 (Tree.new.map (·,m)) := rfl
  rw [Tree.new_eq] at step
  rw [show 2 = 1+1 from rfl,Machine.run_add,step]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem generate (v : V) (n : ℕ) (g : Store) {tree : V}
    (eq : gen Tree.fresh (.vector n g) = some tree) :
    Path (program f gen) p (building v (.vector n g)) 1 (built v tree) := by
  intro b
  let m := (building v (.vector n g)).before (program f gen) p b 0
  change (built v tree).has (Code.resume 38 22
    ((gen Tree.fresh (.vector n g)).map fun r => (.empty,m.write 37 r)))
  rw [eq]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

variable {n w : ℕ} {c : ℕ → Column w}

theorem assembled (v : Leaf.Valid n c) (g : Store) {tree : V}
    (made : f (inputs n c) (inputs n c) n (fun _ => zeros) = some (.vector n g))
    (eq : gen Tree.fresh (.vector n g) = some tree) :
    commit f gen (inputs n c) = some (.pair tree (inputs n c)) := by
  let u := inputs n c
  have h := first f gen v
  unfold array at h
  have a := (checked f gen u (crop n fun j => Rows.word (c j ⟨0,v.count⟩)) v.aligned).trans (prepared f gen _ _)
  have b := (filled f gen u made).trans (allocate f gen u n g)
  have path := (a.trans b).trans (generate f gen u _ _ eq)
  obtain ⟨s,hs⟩ := Entry.restart h
  obtain ⟨m,hm⟩ := Entry.restart (path s)
  unfold commit Code.evaluate Code.eval
  rw [show 15 = 1+(((3+5)+(1+2)+1)+2) from rfl,Code.invoke_add,hs,Machine.run_add,hm]
  rfl

def execute (a : Shake.Primitive) (t : Node.Tagged) :=
  commit (parallel a) (Tree.generate (Node.writer a.hash t))

def tree (d : ℕ) (r : Digest) (g : Store) :=
  Tree.record (.word d) (digest r) (.vector (slots d) g) (.word (2^d))

theorem execute_eq (a : Shake.Primitive) {t : Node.Tagged} (ok : Node.Correct t a.hash)
    {d : ℕ} (hi : d < 32) (v : Leaf.Valid (2^d) c) :
    ∃ g, execute a t (inputs (2^d) c) =
        some (.pair (tree d (root a.hash c d) g) (inputs (2^d) c)) ∧
      Layout.Holds a.hash c d 0 g := by
  have spec := Node.writer_correct ok
  obtain ⟨g,h,all⟩ := Tree.complete_eq (c := c) (f := crop (2^d) (leaves a.hash c))
    spec hi (fun i lt => crop_eq _ lt)
  rw [Tree.complete,Tree.new_eq] at h
  refine ⟨g,?_,all⟩
  exact assembled _ _ v _ (Leaf.parallel_eq a v _) h

end Oracle

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
