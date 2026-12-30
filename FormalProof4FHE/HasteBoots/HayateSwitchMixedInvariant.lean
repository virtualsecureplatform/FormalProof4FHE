module
public import FormalProof4FHE.HasteBoots.HayateSwitchMixedClosure

@[expose] public section
/-! One product per lane and coefficient in a base-by-sextic dot
product. Fewer than 2³¹ groups suffice for reduce192's 159-bit input
bound, with no canonicality assumption on either operand. -/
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

open Wire (Sextic value)
open Tile (Rows row rows iter)

namespace Mixed
open Source.Code (Entry Path Total)
open NativeGoldArithmetic (mul mul_value)

def term (w : Sextic) (x : U) : K := value w * algebraMap Goldilocks K (goldValue x)

theorem coord (w : Sextic) (x : U) (k : Fin 6) :
    basis.equivFun (term w x) k = goldValue (w k) * goldValue x := by
  rw [term,mul_comm,← Algebra.smul_def,map_smul,Pi.smul_apply,smul_eq_mul,
    value,LinearEquiv.apply_symm_apply,mul_comm]
  rfl

def scaled (w : Sextic) (x : U) : Sextic := fun k => mul (w k) x

theorem scaled_value (w : Sextic) (x : U) : value (scaled w x) = term w x := by
  apply basis.equivFun.injective
  rw [value,LinearEquiv.apply_symm_apply]
  funext k
  rw [coord]
  exact mul_value (w k) x

def advance (s : Limbs) (a : Columns) (x : Reg) : Limbs :=
  fun k => addProduct (s k) (a k) x

def Holds (s : Limbs) (n : ℕ) (v : Lane → K) : Prop :=
  ∀ k i, amount (get (s k) i) ≤ n*2^128 ∧
    (amount (get (s k) i) : Goldilocks) = basis.equivFun (v i) k

theorem zero_ok : Holds zero 0 (fun _ => 0) := by
  intro k i
  have z : amount (get (zero k) i) = 0 := rfl
  simp [z]

variable {s : Limbs} {n : ℕ} {v : Lane → K}

attribute [local irreducible] addProduct reduced horizontal

theorem Holds.next (h : Holds s n v) (cap : n < 2^31) (a : Columns) (x : Reg) :
    Holds (advance s a x) (n+1) (fun i => v i + term (lane a i) (x i)) := by
  intro k i
  obtain ⟨bound,hv⟩ := h k i
  have p : (a k i).val * (x i).val ≤ 2^128 := by
    have e := Nat.mul_le_mul (a k i).isLt.le (x i).isLt.le
    exact e
  rw [advance,addProduct_value _ _ _ _ (by omega),Nat.succ_mul,Nat.cast_add,Nat.cast_mul,
    hv,map_add,Pi.add_apply,coord]
  exact ⟨Nat.add_le_add bound p,rfl⟩

theorem Holds.reduced_value (h : Holds s n v) (cap : n < 2^31) (k : Fin 6) (i : Lane) :
    goldValue (reduced (s k) i) = basis.equivFun (v i) k := by
  obtain ⟨p,e⟩ := h k i
  exact (Packed.reduced_value i (by omega)).trans e

theorem Holds.output (h : Holds s n v) (cap : n < 2^31) :
    value (output s) = ∑ i, v i := by
  apply basis.equivFun.injective
  rw [value,LinearEquiv.apply_symm_apply,map_sum]
  funext k
  change goldValue (horizontal (reduced (s k))) = _
  rw [horizontal_value,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => h.reduced_value cap k i)

end Mixed

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
