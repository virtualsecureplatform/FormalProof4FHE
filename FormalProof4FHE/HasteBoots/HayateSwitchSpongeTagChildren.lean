module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeTagAddress

@[expose] public section
/-! The checked source and destination slices carry exactly the two
64-byte digests of this lane. The left copy ends at byte 70 and the
right copy ends at byte 134, each exclusive. -/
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

def digits (d : Digest) : Store W :=
  fun i => if h : i < 64 then octet (d ⟨i,h⟩) else .empty

theorem rangeLeft (hj : j < 8) :
    Path (vm k) p (each k x g j 49) 1 (each k x g j 55 [(45,.word j)]) := by
  intro bank
  refine through 55 hj rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem borrowLeft (hj : j < 8) :
    Path (vm k) p (each k x g j 55 [(45,.word j)]) 1
      (each k x g j 61 [(43,slot j 6 64)]) := by
  intro bank
  let m := (each k x g j 55 [(45,.word j)]).before (vm k) p bank 0
  change (each k x g j 61 _).has (Code.resume 43 61 ((region 6 (grid 8 136 g) j 6 70).map (·,m)))
  rw [region_eq 6 g hj (by decide) (by decide)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem checkLeft (hj : j < 8) :
    Path (vm k) p (each k x g j 61 [(43,slot j 6 64)]) 1
      (each k x g j 65 [(42,slot j 6 64),(51,.word j)]) := by
  intro bank
  refine through 65 hj rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def left (x : Request) (g : Grid W) (j : ℕ) :=
  patch g j 6 64 (digits (x.pair j).1)

theorem copyLeft (hj : j < 8) :
    Path (vm k) p (each k x g j 65 [(42,slot j 6 64),(51,.word j)]) 1
      (each k x (left x g j) j 69) := by
  intro bank
  let e := each k x g j 65 [(42,slot j 6 64),(51,.word j)]
  let m := e.before (vm k) p bank 0
  have step : (vm k).run p (e.start bank) 1 = Code.resume 41 69
      ((copy (grid 8 136 g) j 6 64 (.vector 64 (digits (x.pair j).1))).map
        fun v => (.empty,m.write 6 v)) := by
    dsimp only [m,e]
    interval_cases j <;> rfl
  rw [copy_eq g _ hj (by decide)] at step
  change (each k x (left x g j) j 69).has ((vm k).run p (e.start bank) 1)
  rw [step]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem writeLeft (hj : j < 8) :
    Path (vm k) p (each k x g j 49) 4 (each k x (left x g j) j 69) :=
  (((rangeLeft k x g hj).trans (borrowLeft k x g hj)).trans (checkLeft k x g hj)).trans
    (copyLeft k x g hj)

theorem rangeRight (hj : j < 8) :
    Path (vm k) p (each k x g j 69) 1 (each k x g j 73 [(57,.word j)]) := by
  intro bank
  refine through 73 hj rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem borrowRight (hj : j < 8) :
    Path (vm k) p (each k x g j 73 [(57,.word j)]) 1
      (each k x g j 75 [(55,slot j 70 64)]) := by
  intro bank
  let m := (each k x g j 73 [(57,.word j)]).before (vm k) p bank 0
  change (each k x g j 75 _).has (Code.resume 55 75 ((region 6 (grid 8 136 g) j 70 134).map (·,m)))
  rw [region_eq 6 g hj (by decide) (by decide)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem checkRight (hj : j < 8) :
    Path (vm k) p (each k x g j 75 [(55,slot j 70 64)]) 1
      (each k x g j 77 [(54,slot j 70 64),(63,.word j)]) := by
  intro bank
  refine through 77 hj rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def right (x : Request) (g : Grid W) (j : ℕ) :=
  patch g j 70 64 (digits (x.pair j).2)

theorem copyRight (hj : j < 8) :
    Path (vm k) p (each k x g j 77 [(54,slot j 70 64),(63,.word j)]) 1
      (each k x (right x g j) j 79) := by
  intro bank
  let e := each k x g j 77 [(54,slot j 70 64),(63,.word j)]
  let m := e.before (vm k) p bank 0
  have step : (vm k).run p (e.start bank) 1 = Code.resume 53 79
      ((copy (grid 8 136 g) j 70 64 (.vector 64 (digits (x.pair j).2))).map
        fun v => (.empty,m.write 6 v)) := by
    dsimp only [m,e]
    interval_cases j <;> rfl
  rw [copy_eq g _ hj (by decide)] at step
  change (each k x (right x g j) j 79).has ((vm k).run p (e.start bank) 1)
  rw [step]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem writeRight (hj : j < 8) :
    Path (vm k) p (each k x g j 69) 4 (each k x (right x g j) j 79) :=
  (((rangeRight k x g hj).trans (borrowRight k x g hj)).trans (checkRight k x g hj)).trans
    (copyRight k x g hj)

end Tag

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
