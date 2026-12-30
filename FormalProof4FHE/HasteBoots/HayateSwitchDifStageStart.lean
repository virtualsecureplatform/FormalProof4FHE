module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifStageVM

@[expose] public section
/-! The staged entry point allocates the full domain, copies
exactly the input coefficients and initializes the range of passes.
An arbitrary row outside the input slice cannot affect the buffer. -/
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
open Finset

namespace Dif
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open ConcreteNTTBitReverse (word)
open HayateKeyTransform (low highPart dif evaluation)
open WhirBooleanRows (join)
open Buffers
open Parallel (Padded Zeros Limits bulk dense sparse serial tiles)

namespace Top

variable (n k t : ℕ) (w : F) (v : Row)


def zeroed : Frame Row :=
  ⟨24,[(1,vec k v),(2,.word n),(3,base w),(4,.word t),
        (17,slice 0 n),(22,slice 0 k)],Base.zeros⟩

def padded := patch k Base.zeros v

def initialized : Frame Row :=
  ⟨25,[(1,vec k v),(2,.word n),(3,base w),(4,.word t),(17,slice 0 n)],padded k v⟩

theorem allocate (le : k ≤ n) : Path (alloc n k t w v) 4 (zeroed n k t w v) := by
  intro b
  let m := (alloc n k t w v).before (vm ops) body b 3
  change Code.Entry.has _ (Code.resume 22 24 ((Base.bound (slice 0 n) k).map (·,m)))
  have bound : Base.bound (slice 0 n) k = some (slice 0 k) := by
    simp [Base.bound,slice,le]
  rw [bound]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem copied : Path (zeroed n k t w v) 1 (initialized n k t w v) := by
  intro b
  let m := (zeroed n k t w v).before (vm ops) body b 0
  change Code.Entry.has _ (Code.resume 20 25 (if k = k then
      some (.absent,{m with state := writeAt Base.zeros 0 k v}) else none))
  rw [ite_eq_left rfl,Base.write_zero]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem start :
    Path (initialized n k t w v) 3 (state n n k t 0 w (padded k v)) :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem setup (large : 64 ≤ n) (le : k ≤ n) :
    (state n n k t 0 w (padded k v)).has
      (Code.invoke (vm ops) body 10 (args n k t w v) Base.zeros) := by
  obtain ⟨b,h⟩ := Code.Entry.restart (opening k t w v large)
  rw [Code.invoke_add _ _ 2 8,h]
  exact (((allocate n k t w v le).trans (copied n k t w v)).trans (start n k t w v)) b

theorem initial_zeros : Zeros k n 1 (padded k v) := by
  intro b hb j le _
  have h : b = 0 := by omega
  rw [dropAt,h,zero_mul,zero_add,padded,patch,ite_eq_right (not_lt.mpr le)]
  rfl

end Top

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
