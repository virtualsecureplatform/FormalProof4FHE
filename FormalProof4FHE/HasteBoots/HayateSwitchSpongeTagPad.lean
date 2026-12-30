module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeTagChildren

@[expose] public section
/-! A tagged Merkle preimage occupies 134 bytes. The last two
positions of this 136-byte rate block are both set by the body. -/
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
open Source.Code (Entry Path Total)
namespace Sponge
variable {W : Type}

namespace Tag

variable (k : Kernel W) (x : Request) (g : Grid W) {i j : ℕ}

def spaced (g : Grid W) (j : ℕ) := place g j 134 (.word 31)
def final (g : Grid W) (j : ℕ) := place (spaced g j) j 135 (.word 128)

theorem endRange (hj : j < 8) : Path (vm k) p (each k x g j 79) 2
    (each k x g j 83 [(65,.word j),(67,.word 134)]) := by
  intro b
  refine through 81 hj rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem separator (hj : j < 8) :
    Path (vm k) p (each k x g j 83 [(65,.word j),(67,.word 134)]) 2
      (each k x (spaced g j) j 87 [(69,.word j),(71,.word 135)]) := by
  intro b
  refine through 85 hj rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,replace_grid g _ hj (by decide),rfl,trivial⟩

theorem highBit (hj : j < 8) :
    Path (vm k) p (each k x (spaced g j) j 87 [(69,.word j),(71,.word 135)]) 1
      (loop k x (final g j) (j+1)) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,replace_grid (spaced g j) _ hj (by decide),rfl,trivial⟩

def fill (x : Request) (g : Grid W) (j : ℕ) :=
  final (right x (left x (header x g j) j) j) j

theorem row (hj : j < 8) : Path (vm k) p (loop k x g j) 24 (loop k x (fill x g j) (j+1)) := by
  have prepared := headerWritten k x g hj
  have children := (prepared.trans (writeLeft k x _ hj)).trans (writeRight k x _ hj)
  exact ((children.trans (endRange k x _ hj)).trans (separator k x _ hj)).trans (highBit k x _ hj)

end Tag

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
