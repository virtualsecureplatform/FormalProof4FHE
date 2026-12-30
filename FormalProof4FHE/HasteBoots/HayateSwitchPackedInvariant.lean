module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedBuffer

@[expose] public section
/-! Each active lane represents a sum in the sextic field. Keep the
two integer diagonals until the last reduction. The bound holds for
arbitrary u64 inputs throughout a complete tile. -/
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
open HayateGoldSix.Lazy (IJ direct wrapped coeff prod convolution convolution_bound convolution_eq)

def lane (a : Columns) (i : Lane) : Sextic := fun k => a k i

theorem lane_columns (a : ℕ → Sextic) (n : ℕ) (i : Lane) :
    lane (columns a n) i = a (n+i.val) := rfl

theorem top_combine (s : Buffer) (a b : Columns) (k : Fin 6) :
    (combine s a b).top k = terms a b (s.top k) (wrapped k) := by
  fin_cases k <;> rfl

attribute [local irreducible] addProduct

theorem terms_value (a b : Columns) (i : Lane) (s : Tris) (l : List IJ)
    (cap : amount (get s i) + coeff (lane a i) (lane b i) l < 2^192) :
    amount (get (terms a b s l) i) =
      amount (get s i) + coeff (lane a i) (lane b i) l := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih =>
    have eq : coeff (lane a i) (lane b i) (p::l) =
        (a p.1 i).val*(b p.2 i).val + coeff (lane a i) (lane b i) l := by
      rw [coeff,List.map_cons,List.sum_cons]
      rfl
    rw [eq,← Nat.add_assoc] at cap ⊢
    have h := addProduct_value s (a p.1) (b p.2) i (by omega)
    rw [← h] at cap ⊢
    exact ih _ cap

def combined (s : Buffer) (k : Fin 6) (i : Lane) :=
  amount (get (s.u k) i) + amount (get (s.top k) i) * 7

def Represents (s : Buffer) (n : ℕ) (v : Lane → K) : Prop :=
  ∀ k i, combined s k i ≤ n * (36 * 2^128) ∧
    (combined s k i : Goldilocks) = basis.equivFun (v i) k

theorem empty_ok : Represents empty 0 (fun _ => 0) := by
  intro k i
  have z : combined empty k i = 0 := by fin_cases k <;> rfl
  simp [z]

variable {s : Buffer} {n : ℕ} {v : Lane → K}

theorem Represents.next (h : Represents s n v) (lt : n < 2^20) (a b : Columns) :
    Represents (combine s a b) (n+1) (fun i => v i + value (lane a i)*value (lane b i)) := by
  intro k i
  obtain ⟨bound,hv⟩ := h k i
  have hp := convolution_bound (lane a i) (lane b i) k
  have eq : combined (combine s a b) k i =
      combined s k i + convolution (lane a i) (lane b i) k := by
    unfold combined at bound ⊢
    unfold convolution at hp ⊢
    rw [top_combine]
    change amount (get (terms a b (s.u k) (direct k)) i) + _ = _
    rw [terms_value _ _ _ _ _ (by omega),terms_value _ _ _ _ _ (by omega)]
    omega
  rw [eq,Nat.succ_mul,Nat.cast_add,hv,convolution_eq,map_add,Pi.add_apply]
  exact ⟨Nat.add_le_add bound hp,rfl⟩

theorem Represents.bounded (h : Represents s n v) (cap : n ≤ 2^20) (k : Fin 6) (i : Lane) :
    amount (get (s.u k) i) < 2^154 ∧ amount (get (s.top k) i) < 2^154 := by
  have bound := (h k i).1
  unfold combined at bound
  omega

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
