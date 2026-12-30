module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifStageLoop

@[expose] public section
/-! The release WHIR staged routine returns the full allocated
domain. Every field value agrees with recursive DIF on the padded
coefficient vector. -/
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

def staged (n k t : ℕ) (w : F) (v : Row) :=
  Code.eval (engine Words.fieldSource Base.clean ops) body (10+fuel t) (args n k t w v) Base.zeros

theorem staged_eq {t k : ℕ} (h : Limits t d 1 k) (v : Row) :
    ∃ z, staged (2^d) k t (generator d) v = some (slice 0 (2^d),z) ∧
      Same (2^d) z (dif d (generator d) (padded k v)) := by
  have large : 64 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ d by
    have := h.depth; omega)
  have le : k ≤ 2^d := by have := h.rate; omega
  have done := loop h (zero_add t) (padded k v) (initial_zeros (2^d) k v)
  unfold entry Exit.post at done
  rw [one_mul] at done
  obtain ⟨x,z,run,hx,post⟩ := done.use (setup (2^d) k t (generator d) v large le)
  refine ⟨z,?_,post.one⟩
  rw [staged,Words.fieldSource_eq,Base.clean_eq]
  apply Code.eval_iff.mpr
  rw [Code.invoke_add _ _ 10,run,hx]

def passes (n : ℕ) :=
  if n ≥ 65536 then 4 else if n ≥ 4096 then 3 else if n ≥ 256 then 2 else 0

def selectedAt (n : ℕ) := if n ≥ 65536 then 2 else if n ≥ 4096 then 4 else 6

abbrev StagedFn := ℕ → ℕ → ℕ → F → Row → Option (V × Row)

def outer (f : StagedFn) : Machine Data Row :=
  ⟨globals,fun id xs m =>
    match id,xs with
    | 419,[.vector k get,.word n,.custom (.base w),.word t] => do
      let (x,u) ← f n k t w (read get)
      some (x,{m with state := u})
    | _,_ => none⟩

def inputs (n k : ℕ) (w : F) (v : Row) : List V := [vec k v,.word n,base w]

def chosen (n k : ℕ) (w : F) (v : Row) : Frame Row :=
  ⟨3,[(1,vec k v),(2,.word n),(3,base w),(4,.word (passes n))],Base.zeros⟩

theorem choose (f : StagedFn) (k : ℕ) (w : F) (v : Row) (lo : 11 ≤ d) (hi : d ≤ 20) :
    (chosen (2^d) k w v).has (Code.invoke (outer f) Code.fftNtt (selectedAt (2^d))
      (inputs (2^d) k w v) Base.zeros) := by
  interval_cases d <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def run (f : StagedFn) (n k : ℕ) (w : F) (v : Row) :=
  Code.eval (outer f) Code.fftNtt (selectedAt n + 2) (inputs n k w v) Base.zeros

theorem call_staged (f : StagedFn) (k : ℕ) (w : F) (v : Row)
    (lo : 11 ≤ d) (hi : d ≤ 20) {x : V} {z : Row}
    (h : f (2^d) k (passes (2^d)) w v = some (x,z)) :
    run f (2^d) k w v = some (x,z) := by
  obtain ⟨b,start⟩ := Code.Entry.restart (choose f k w v lo hi)
  let e := chosen (2^d) k w v
  let m := e.before (outer f) Code.fftNtt b 0
  have step : (outer f).run Code.fftNtt (e.start b) 1 =
      Code.resume 0 11 (show Option (V × Locals Data Row) from do
        let (y,u) ← f (2^d) k (passes (2^d)) w v
        some (y,{m with state := u})) := rfl
  rw [run,Code.eval,Code.invoke_add _ _ _ 2,start,show (2 : ℕ) = 1+1 from rfl,
    Machine.run_add,step,h]
  rfl

theorem limits {k : ℕ} (lo : 11 ≤ d) (hi : d ≤ 20) (rate : 4*k ≤ 2^d) :
    Limits (passes (2^d)) d 1 k := by
  have bound : passes (2^d) ≤ 4 ∧ 0 < passes (2^d) := by
    interval_cases d <;> decide +kernel
  refine ⟨by omega,hi,Or.inl rfl,fun _ => bound.2,by simpa using rate,?_⟩
  rw [one_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem run_eq {k : ℕ} (lo : 11 ≤ d) (hi : d ≤ 20) (rate : 4*k ≤ 2^d) (v : Row) :
    ∃ z, run staged (2^d) k (generator d) v = some (slice 0 (2^d),z) ∧
      Same (2^d) z (dif d (generator d) (padded k v)) := by
  obtain ⟨z,r,h⟩ := staged_eq (limits lo hi rate) v
  exact ⟨z,call_staged _ _ _ _ lo hi r,h⟩

end Top

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
