module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifSerialCall

@[expose] public section
/-! The serial loop completes the high half with the matched table,
squares the generator and recurs on the low half. When the lookup
stops it copies the entire scalar fallback result into the prefix. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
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

namespace Serial

variable (v : Row)

def ready (d : ℕ) : Frame Row :=
  ⟨17,[(2,base (generator (d+1))),(4,.present (table d (generator (d+1)))),
       (9,table d (generator (d+1))),(13,slice 0 (2^d)),(14,slice (2^d) (2^d))],sumDiff d v⟩

def transformed (d : ℕ) : Frame Row :=
  ⟨23,[(2,base (generator (d+1))),(4,.present (table d (generator (d+1)))),
       (13,slice 0 (2^d))],updated d (generator (d+1)) v⟩

theorem add_sub (d : ℕ) (lo : 5 ≤ d) (hi : d ≤ 19) : Path (divided v d) 1 (ready v d) := by
  intro b
  let m := (divided v d).before vm Code.fftSerial b 0
  change Code.Entry.has _ (Code.resume 18 17 (if (2^d : ℕ) = 2^d then
    (Butterfly.run 0 (2^d) (2^d) v).map
      (fun u => (.absent,{m with state := u})) else none))
  rw [ite_eq_left rfl,Butterfly.serial d v lo hi]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem odd_path (d : ℕ) (lo : 5 ≤ d) (hi : d ≤ 19) : Path (ready v d) 2 (transformed v d) := by
  intro b
  let m := (ready v d).before vm Code.fftSerial b 1
  change Code.Entry.has _ (Code.resume 21 23 (if (2^d : ℕ) = 2^d then
    (executeTransform d (twiddles d (generator (d+1))) (2^d) (2^d) (sumDiff d v)).map
      (fun u => (.absent,{m with state := u})) else none))
  rw [ite_eq_left rfl,executeTransform_eq _ _ _ _ _ lo hi]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem increment (lo : 5 ≤ d) (hi : d ≤ 19) :
    Path (transformed v d) 4 (state d (generator d) (updated d (generator (d+1)) v)) := by
  intro b
  refine ⟨rfl,rfl,?_,rfl,trivial⟩
  change base (generator (d+1)*generator (d+1)) = base (generator d)
  rw [← pow_two,square lo hi]

theorem large (lo : 5 ≤ d) (hi : d ≤ 19) :
    Path (state (d+1) (generator (d+1)) v) 12
      (state d (generator d) (updated d (generator (d+1)) v)) :=
  ((((full v lo hi).trans (divide v d)).trans (add_sub v d lo hi)).trans
    (odd_path v d lo hi)).trans (increment v lo hi)

variable (w : F)

def baseCall : Frame Row :=
  ⟨22,[(2,base w),(3,slice 0 32),(34,slice 0 32),(35,.word 32)],v⟩

theorem to_base : Path (miss v w) 4 (baseCall v w) :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def copying (z : Row) : Frame Row :=
  ⟨25,[(3,slice 0 32),(33,vec 32 z)],v⟩

theorem copied (f : BaseFn) {z : Row} (h : f 32 w v = some (slice 0 32,z)) :
    Code.Path ⟨globals,call cached f⟩ Code.fftSerial (baseCall v w) 1 (copying v z) := by
  intro b
  let m := (baseCall v w).before ⟨globals,call cached f⟩ Code.fftSerial b 0
  change Code.Entry.has _ (Code.resume 33 25
    (if (32 : ℕ) = 32 then (show Option (V × Locals Data Row) from do
      let (.custom (.slice start count),v) ← f 32 w (dropAt v 0) | none
      some (vec count (dropAt v start),m)) else none))
  have drop (x : Row) : dropAt x 0 = x := by funext j; simp [dropAt]
  rw [ite_eq_left rfl,drop,h]
  change Code.Entry.has _ (Code.resume 33 25 (some (vec 32 (dropAt z 0),m)))
  rw [drop]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem tail (z : Row) : Total (copying v z) 4
    (fun x u => x = .absent ∧ u = writeAt v 0 32 z) :=
  Code.Total.returned (v := .absent) (s := writeAt v 0 32 z) (fun _ => rfl) ⟨rfl,rfl⟩

-- Compose the checked paths without expanding all five fallback passes again.
attribute [local irreducible] Machine.run

theorem from_copy (z : Row) (h : Path (baseCall v w) 1 (copying v z))
    (t : Same 32 z (dif 5 w v)) :
    Total (state 5 w v) 12 (fun x u => x = .absent ∧ Result 5 w v u) := by
  have path := ((short v w).trans (to_base v w)).trans h
  have tot := (tail v z).after path (m := 12) le_rfl
  intro b
  obtain ⟨x,u,e,hx,hu⟩ := tot b
  refine ⟨x,u,e,hx,?_⟩
  rw [hu]
  constructor
  · intro i hi
    rw [Base.write_zero,patch,ite_eq_left (show i < 32 from hi)]
    exact t i hi
  · intro i hi
    exact later z v 0 32 hi

theorem small :
    Total (state 5 w v) 12 (fun x u => x = .absent ∧ Result 5 w v u) := by
  obtain ⟨z,h,t⟩ := Base.fallback_eq v w
  exact from_copy v w z (copied v w Base.fallback (z := z) h) t

end Serial

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
