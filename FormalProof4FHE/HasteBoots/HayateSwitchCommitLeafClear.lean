module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitLeafState

@[expose] public section
/-! Follow the outer iterator, select the mutable buffer, check
the wrapped column address and replace previous contents. The first
append is the actual eight-byte array literal in the Rust body. -/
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

def clearing (j : ℕ) : Frame :=
  ⟨11,(13,.present (entries j)) :: x.live (j+1) g,()⟩

def filling (j pc : ℕ) (xs : Bytes) : Frame :=
  ⟨pc,[(18,slot j),(19,.word (x.index j))] ++ x.live (j+1) (put g j xs),()⟩

theorem next (hj : j < 8) : Path (vm h) p (x.loop j g) 2 (x.clearing g j) := by
  intro b
  let m := (x.loop j g).before (vm h) p b 0
  have first : (vm h).run p ((x.loop j g).start b) 1 = Code.resume 13 9
      (some ((step 8 entries j).1,m.write 12 (step 8 entries j).2)) := rfl
  rw [step,ite_eq_left hj] at first
  rw [show 2 = 1+1 from rfl,Machine.run_add,first]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem cleared (hj : j < 8) :
    Path (vm h) p (x.clearing g j) 1 (x.filling g j 16 []) := by
  intro b
  let m := (x.clearing g j).before (vm h) p b 0
  change (x.filling g j 16 []).has (Code.resume 23 16
    ((edit (.vector 8 g) j none).map fun v => (.empty,m.write buf v)))
  rw [clear _ hj]
  have eq : (x.group*8%2^64+j)%2^64 = x.index j := by
    have := x.fits
    have := x.room
    unfold index
    omega
  exact ⟨rfl,rfl,rfl,congrArg Cell.word eq,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def tag := NativeTranscript.utf8 "PRS-col1"

theorem tagged (hj : j < 8) :
    Path (vm h) p (x.filling g j 16 []) 1 (x.filling g j 20 tag) := by
  intro b
  let m := (x.filling g j 16 []).before (vm h) p b 0
  change (x.filling g j 20 tag).has (Code.resume 25 20
    ((edit (.vector 8 (put g j [])) j (some tag)).map fun v => (.empty,m.write buf v)))
  rw [append _ hj]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Work

end Leaf

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
