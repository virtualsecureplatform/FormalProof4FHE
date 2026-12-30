module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeTagFrame

@[expose] public section
/-! The four little-endian bytes of the wrapped absolute parent
index go to positions two through five of the selected lane. -/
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

open TranscriptFrame (littleEndian)

def slot (j start len : ℕ) : V W := .custom (.portion 6 j start len)

def indexBytes (x : Request) (j : ℕ) : Store W := values (littleEndian 4 (address x j))

theorem addressRange (hj : j < 8) :
    Path (vm k) p (each k x g j 35 [(33,.word j)]) 1
      (each k x g j 39 [(31,slot j 2 4)]) := by
  intro b
  let m := (each k x g j 35 [(33,.word j)]).before (vm k) p b 0
  change (each k x g j 39 _).has (Code.resume 31 39 ((region 6 (grid 8 136 g) j 2 6).map (·,m)))
  rw [region_eq 6 g hj (by decide) (by decide)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem indexWrite (hj : j < 8) :
    Path (vm k) p (each k x g j 39 [(31,slot j 2 4)]) 2
      (each k x (patch g j 2 4 (indexBytes x j)) j 49) := by
  intro b
  let m := (each k x g j 39 [(31,slot j 2 4)]).before (vm k) p b 1
  change (each k x _ j 49).has (Code.resume 29 49
    ((copy (grid 8 136 g) j 2 4 (.vector 4 (indexBytes x j))).map
      (fun v => (.empty,m.write 6 v))))
  rw [copy_eq g _ hj (by decide)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def header (x : Request) (g : Grid W) (j : ℕ) := patch (head x g j) j 2 4 (indexBytes x j)

theorem headerWritten (hj : j < 8) :
    Path (vm k) p (loop k x g j) 11 (each k x (header x g j) j 49) :=
  (((((take k x g hj).trans (first k x g hj)).trans (writeTag k x g hj)).trans
    (writeLevel k x g hj)).trans (addressRange k x _ hj)).trans (indexWrite k x _ hj)

end Tag

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
