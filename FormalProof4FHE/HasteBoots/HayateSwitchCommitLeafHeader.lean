module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitLeafClear

@[expose] public section
/-! The column index and lane count are taken from distinct slots and
appended in that order. The first row iterator sees the captured
matrix and an empty column prefix after the header. -/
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

namespace Leaf
open NativeFieldRepresentation
open WhirMultiProof (Raw raw)
open TranscriptFrame (littleEndian)

namespace Work
variable (x : Work) (h : HashFn) (g : Store) {j r : ℕ}

theorem indexed (hj : j < 8) :
    Path (vm h) p (x.filling g j 20 tag) 2
      (x.filling g j 28 (tag ++ littleEndian 8 (x.index j))) := by
  intro b
  let m := (x.filling g j 20 tag).before (vm h) p b 1
  change (x.filling g j 28 _).has (Code.resume 30 28
    ((edit (.vector 8 (put g j tag)) j (some (littleEndian 8 (x.index j)))).map
      fun v => (.empty,m.write buf v)))
  rw [append _ hj]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem width (hj : j < 8) :
    Path (vm h) p (x.filling g j 28 (tag ++ littleEndian 8 (x.index j))) 3
      (x.filling g j 34 (x.header j)) := by
  intro b
  let old := tag ++ littleEndian 8 (x.index j)
  let m := (x.filling g j 28 old).before (vm h) p b 2
  change (x.filling g j 34 _).has (Code.resume 38 34
    ((edit (.vector 8 (put g j old)) j (some (littleEndian 8 x.w))).map
      fun v => (.empty,m.write buf v)))
  rw [append _ hj]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem first (j : ℕ) :
    Path (vm h) p (x.filling g j 34 (x.header j)) 2 (x.reading j 0 g) := by
  intro b
  unfold reading
  rw [empty]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem opened (hj : j < 8) : Path (vm h) p (x.loop j g) 11 (x.reading j 0 g) :=
  (((((x.next h g hj).trans (x.cleared h g hj)).trans
    (x.tagged h g hj)).trans (x.indexed h g hj)).trans (x.width h g hj)).trans (x.first h g j)

end Work

end Leaf

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
