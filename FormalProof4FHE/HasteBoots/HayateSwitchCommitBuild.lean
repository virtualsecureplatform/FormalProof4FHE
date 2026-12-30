module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitAllocate

@[expose] public section
/-! The builder returns the root at the last slot of the allocation
it actually writes. Every occupied level is accounted for. -/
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

namespace Grow
open Walk (Writer Correct)

def filled (d : ℕ) (g : Store) : Frame :=
  ⟨12,[(1,Code.borrow p),(5,.word d),(8,.word (slots d)),(slot,.vector (slots d) g)],()⟩

def atRoot (d : ℕ) (g : Store) : Frame :=
  ⟨13,[(8,.word (slots d)),(20,.word d),(24,.vector (slots d) g),(slot,.vector (slots d) g)],()⟩

def answer (d : ℕ) (g : Store) (r : Digest) : Frame :=
  ⟨14,[(20,.word d),(22,digest r),(slot,.vector (slots d) g)],()⟩

variable {w : Writer} {H : Hash} {n d : ℕ} {c : ℕ → Column n} {f g : Store}

theorem fill (h : Walk.run w d (.vector (slots d) f) = some (.vector (slots d) g)) :
    Path (vm w) p (filling d f) 1 (filled d g) := by
  intro b
  let m := (filling d f).before (vm w) p b 0
  change (filled d g).has (Code.resume 14 12 ((Walk.run w d (.vector (slots d) f)).map
    (fun v => (.empty,m.write slot v))))
  rw [h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem view (w : Writer) (d : ℕ) (g : Store) : Path (vm w) p (filled d g) 1 (atRoot d g) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem read (w : Writer) (find : Lookup) (r : Digest)
    (eq : find (.vector (slots d) g) (slots d) = some (digest r)) :
    Path (program w find) p (atRoot d g) 1 (answer d g r) := by
  intro b
  let m := (atRoot d g).before (program w find) p b 0
  change (answer d g r).has (Code.resume 22 14
    ((find (.vector (slots d) g) (slots d)).map (·,m)))
  rw [eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem build_eq (spec : Correct w H) (old z : V) (hi : d < 32)
    (leaves : ∀ i, i < 2^d → f i = digest (H (leaf i (c i)))) :
    ∃ g, build w old (.vector (2^d) f) z =
        some (.pair (.word d) (digest (root H c d)),.vector (slots d) g) ∧
      Layout.Holds H c d 0 g := by
  obtain ⟨g,run,ok⟩ := Walk.run_eq spec (Layout.prepared H c d f z leaves) hi
  have a := (dimensions w d f z hi).trans (prepare w d f z)
  have b := (a.trans (replace w d _)).trans (fill run)
  have all := (b.trans (view w d g)).trans (read w lastSlot _ (lastSlot_eq _ _ (Layout.nonempty d) (Layout.fits hi) _ (Layout.result H c ok)))
  obtain ⟨m,hm⟩ := Entry.restart (measure w d f z old hi)
  have endAt : (answer d g (root H c d)).has (Code.invoke (vm w) p 9
      (Code.external p (args (.vector (2^d) f) z) old) ()) := by
    rw [show 9 = 2+7 from rfl,Code.invoke_add,hm]
    exact all m
  obtain ⟨s,h⟩ := Entry.restart endAt
  refine ⟨g,?_,ok⟩
  rw [build,Code.mutate,h]
  rfl

end Grow

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
