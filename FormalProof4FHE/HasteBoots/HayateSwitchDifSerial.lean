module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifSerialLoop

@[expose] public section
/-! Complete serial execution on a power-of-two prefix. The
right halves finalized in earlier iterations are never overwritten.
The last closure applies the same serial kernel to one local chunk. -/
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

namespace Serial


def steps (d : ℕ) := (d-5+1)*12

attribute [local irreducible] Base.fallback cached

theorem loop (d : ℕ) (lo : 5 ≤ d) (hi : d ≤ 20) (v : Row) :
    Total (state d (generator d) v) (steps d)
      (fun x u => x = .absent ∧ Result d (generator d) v u) := by
  induction d generalizing v with
  | zero => omega
  | succ d ih =>
    by_cases enough : 5 ≤ d
    · have h : steps (d+1) = 12 + steps d := by unfold steps; omega
      intro b
      rw [h,Machine.run_add]
      obtain ⟨x,z,e,hx,res⟩ := (ih enough (by omega) _).use
        (large v enough (by omega) b)
      exact ⟨x,z,e,hx,extend enough (by omega) res⟩
    · have eq : d = 4 := by omega
      subst d
      exact small _ _

def run (n : ℕ) (w : F) (v : Row) :=
  Code.eval sourceVM Code.fftSerial (1+steps n.log2) [slice 0 n,base w] v

theorem run_eq (lo : 5 ≤ d) (hi : d ≤ 20) (v : Row) :
    ∃ z, run (2^d) (generator d) v = some (.absent,z) ∧ Result d (generator d) v z := by
  have start : (state d (generator d) v).has (Code.invoke vm Code.fftSerial 1
      [slice 0 (2^d),base (generator d)] v) := ⟨rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨x,z,step,rfl,done⟩ := (loop d lo hi v).use start
  refine ⟨z,?_,done⟩
  rw [run,sourceVM_eq]
  apply Code.eval_iff.mpr
  rw [Nat.log2_two_pow,Code.invoke_add _ _ 1]
  exact step

def chunkVM (f : BaseFn) : Machine Data Row :=
  ⟨globals,fun id xs m =>
    match id,xs with
    | 460,[.custom (.slice 0 n),.custom (.base w)] => do
      let (x,v) ← f n w m.state
      some (x,{m with state := v})
    | _,_ => none⟩

def chunk (f : BaseFn) (n : ℕ) (w : F) (v : Row) :=
  Code.eval (chunkVM f) Code.serialChunk 2 [ok (base w),ok (slice 0 n)] v

theorem chunk_call (f : BaseFn) (n : ℕ) (w : F) (v z : Row)
    (h : f n w v = some (.absent,z)) :
    chunk f n w v = some (.absent,z) := by
  let m := Code.before (chunkVM f) Code.serialChunk 0 [ok (base w),ok (slice 0 n)] v
  have start : Code.invoke (chunkVM f) Code.serialChunk 1 [ok (base w),ok (slice 0 n)] v =
      Code.resume 4 2 (show Option (V × Locals Data Row) from do
        let (x,u) ← f n w v
        some (x,{m with state := u})) := rfl
  rw [chunk,Code.eval,Code.invoke_add _ _ 1 1,start,h]
  rfl

theorem chunk_eq (lo : 5 ≤ d) (hi : d ≤ 20) (v : Row) :
    ∃ z, chunk run (2^d) (generator d) v = some (.absent,z) ∧
      Same (2^d) z (dif d (generator d) v) := by
  obtain ⟨z,h,r⟩ := run_eq lo hi v
  exact ⟨z,chunk_call _ _ _ _ _ h,r.1⟩

end Serial

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
