module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedSites

@[expose] public section
/-! Concatenate the six calls for each coefficient in instruction
order. The folded stores agree with the direct and wrapped diagonal
lists for every entry of both parts of the buffer. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Packed
open NativeFields NativeFieldRepresentation
open HayateGoldSix HayateGoldSix.Simd

namespace Diagonals
open Source.Code (Path Entry)

namespace Job
variable (t : Job)

def partialAt (t : Job) (s : Buffer) : ℕ → Buffer
  | 0 => s
  | n+1 =>
    let u := partialAt t s n
    let i : Fin 6 := ⟨n%6,Nat.mod_lt _ (by decide)⟩
    let j : Fin 6 := ⟨(6+n/6-i.val)%6,Nat.mod_lt _ (by decide)⟩
    if i.val ≤ n/6 then
      if h : n/6 < 6 then low u ⟨n/6,h⟩ (t.a i) (t.b j) else u
    else if h : n/6 < 5 then high u ⟨n/6,h⟩ (t.a i) (t.b j) else u

attribute [local irreducible] Machine.run addProduct

theorem folded (s : Buffer) : t.partialAt s 36 = combine s t.a t.b := by
  change Buffer.mk _ _ = Buffer.mk _ _
  congr 1 <;> funext k <;> fin_cases k <;> rfl

theorem path0 (s : Buffer) :
    Path vm body (t.frame 0 (t.partialAt s 0)) 36
      (t.frame 6 (t.partialAt s 6)) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := t.row0
  exact ((((((t.direct (k := 0) h0 (t.partialAt s 0)).trans
    (t.wrapped (k := 0) h1 _)).trans
    (t.wrapped (k := 0) h2 _)).trans
    (t.wrapped (k := 0) h3 _)).trans
    (t.wrapped (k := 0) h4 _)).trans
    (t.wrapped (k := 0) h5 _))

theorem path1 (s : Buffer) :
    Path vm body (t.frame 6 (t.partialAt s 6)) 36
      (t.frame 12 (t.partialAt s 12)) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := t.row1
  exact ((((((t.direct (k := 1) h0 (t.partialAt s 6)).trans
    (t.direct (k := 1) h1 _)).trans
    (t.wrapped (k := 1) h2 _)).trans
    (t.wrapped (k := 1) h3 _)).trans
    (t.wrapped (k := 1) h4 _)).trans
    (t.wrapped (k := 1) h5 _))

theorem path2 (s : Buffer) :
    Path vm body (t.frame 12 (t.partialAt s 12)) 36
      (t.frame 18 (t.partialAt s 18)) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := t.row2
  exact ((((((t.direct (k := 2) h0 (t.partialAt s 12)).trans
    (t.direct (k := 2) h1 _)).trans
    (t.direct (k := 2) h2 _)).trans
    (t.wrapped (k := 2) h3 _)).trans
    (t.wrapped (k := 2) h4 _)).trans
    (t.wrapped (k := 2) h5 _))

theorem path3 (s : Buffer) :
    Path vm body (t.frame 18 (t.partialAt s 18)) 36
      (t.frame 24 (t.partialAt s 24)) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := t.row3
  exact ((((((t.direct (k := 3) h0 (t.partialAt s 18)).trans
    (t.direct (k := 3) h1 _)).trans
    (t.direct (k := 3) h2 _)).trans
    (t.direct (k := 3) h3 _)).trans
    (t.wrapped (k := 3) h4 _)).trans
    (t.wrapped (k := 3) h5 _))

theorem path4 (s : Buffer) :
    Path vm body (t.frame 24 (t.partialAt s 24)) 36
      (t.frame 30 (t.partialAt s 30)) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := t.row4
  exact ((((((t.direct (k := 4) h0 (t.partialAt s 24)).trans
    (t.direct (k := 4) h1 _)).trans
    (t.direct (k := 4) h2 _)).trans
    (t.direct (k := 4) h3 _)).trans
    (t.direct (k := 4) h4 _)).trans
    (t.wrapped (k := 4) h5 _))

theorem path5 (s : Buffer) :
    Path vm body (t.frame 30 (t.partialAt s 30)) 36
      (t.frame 36 (t.partialAt s 36)) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := t.row5
  exact ((((((t.direct (k := 5) h0 (t.partialAt s 30)).trans
    (t.direct (k := 5) h1 _)).trans
    (t.direct (k := 5) h2 _)).trans
    (t.direct (k := 5) h3 _)).trans
    (t.direct (k := 5) h4 _)).trans
    (t.direct (k := 5) h5 _))

theorem through (s : Buffer) :
    Path vm body (t.frame 0 s) 216 (t.frame 36 (combine s t.a t.b)) := by
  rw [← t.folded]
  exact (((((t.path0 s).trans (t.path1 s)).trans (t.path2 s)).trans (t.path3 s)).trans
    (t.path4 s)).trans (t.path5 s)

end Job
end Diagonals

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
