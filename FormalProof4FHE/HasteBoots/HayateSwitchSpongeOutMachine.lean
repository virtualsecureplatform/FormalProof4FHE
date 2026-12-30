module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeSteps

@[expose] public section
/-! Execution model for extract_8x64. An unaligned SIMD store writes
eight u64 values to the temporary array in lane order. The returned
digest bytes must be read from the output array built by the method. -/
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

namespace Squeeze

def temporary (k : Kernel W) (v : Vector W) : Store W := fun i =>
  if hi : i < 8 then part (k.store (v ⟨i,hi⟩)) else .empty

def calls (k : Kernel W) : Calls (Data W) Unit := fun id xs m =>
  match id,xs with
  | 171,[r] => (range r).map (·,m)
  | 172,[.ptr a] => next a m
  | 805,[.ptr a] => some (.ptr a,m)
  | 806,[.ptr a,.custom (.simd v)] => do
    let .vector 8 _ := m.slots a | none
    some (.empty,m.write a (.vector 8 (temporary k v)))
  | 807,[.subptr a [i],r] => (index a (m.slots a) i r).map (·,m)
  | 194,[.custom (.part c)] => some (bytes 8 c,m)
  | 451,[.custom (.portion a i start len),v] => copyTo a i start len v m
  | _,_ => none

def vm (k : Kernel W) : VM W := ⟨fun _ => .empty,calls k⟩
abbrev p := Code.squeezeEight

def inFrame (s : State W) (w : ℕ) (g : Grid W) : Frame W :=
  ⟨3,[(1,packed s),(2,grid 8 8 g),(6,counter w 8)],()⟩

def active (s : State W) (w : ℕ) (g : Grid W) : Frame W :=
  ⟨7,[(1,packed s),(2,grid 8 8 g),(6,counter (w+1) 8),(7,.present (.word w))],()⟩

def storing (s : State W) (w : ℕ) (g : Grid W) : Frame W :=
  ⟨12,[(1,packed s),(2,grid 8 8 g),(6,counter (w+1) 8),(11,.word w),
    (12,.vector 8 (fun _ => .word 0)),(15,.ptr 12)],()⟩

def loaded (s : State W) (w : ℕ) (g : Grid W) : Frame W :=
  ⟨15,[(1,packed s),(2,grid 8 8 g),(6,counter (w+1) 8),(11,.word w),
    (12,.vector 8 (fun _ => .word 0)),(14,.ptr 12),(19,.word w)],()⟩

def core (k : Kernel W) (s : State W) (w i : ℕ) (g : Grid W) : Live (Data W) :=
  [(1,packed s),(2,grid 8 8 g),(6,counter (w+1) 8),(11,.word w),
    (12,.vector 8 (temporary k (s w))),(23,counter i 8)]

def inner (k : Kernel W) (s : State W) (w i : ℕ) (g : Grid W) : Frame W :=
  ⟨26,core k s w i g,()⟩

variable (k : Kernel W) (s : State W) {w : ℕ} (g : Grid W)

theorem enter : (inFrame s 0 blank).has (Code.invoke (vm k) p 2 [packed s] ()) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem pick (hw : w < 8) : Path (vm k) p (inFrame s w g) 2 (active s w g) := by
  intro b
  refine more 6 7 5 hw rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem pointer (w : ℕ) : Path (vm k) p (active s w g) 1 (storing s w g) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem cast (hw : w < 25) : Path (vm k) p (storing s w g) 1 (loaded s w g) := by
  intro b
  refine through 15 hw rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem stored (hw : w < 25) : Path (vm k) p (loaded s w g) 3 (inner k s w 0 g) := by
  intro b
  let m := (loaded s w g).before (vm k) p b 0
  have step : (vm k).run p ((loaded s w g).start b) 1 =
      Code.resume 13 19 (calls k 806 [.ptr 12,if w < 25 then simd (s w) else .empty] m) := rfl
  rw [ite_eq_left hw] at step
  rw [show 3 = 1+2 from rfl,Machine.run_add,step]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem openWord (hw : w < 8) :
    Path (vm k) p (inFrame s w g) 7 (inner k s w 0 g) :=
  (((pick k s g hw).trans (pointer k s g w)).trans (cast k s g (by omega))).trans
    (stored k s g (by omega))

end Squeeze

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
