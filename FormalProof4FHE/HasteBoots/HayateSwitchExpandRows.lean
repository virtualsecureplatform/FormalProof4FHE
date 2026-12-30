module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameLinear
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePath
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeExpand

@[expose] public section
/-! The equality table is doubled from low bits to high bits. The
new half uses the next coordinate and the original half uses its complement. -/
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
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Expansion
variable {a : Setup} {j k : Fin 6} {d n : ℕ}


abbrev V := Cell K
abbrev Fn := ℕ → K

def extend (γ : Fin d → K) (i : ℕ) : K :=
  if h : i < d then γ ⟨i,h⟩ else 0

def coeff (z : Fn) (k i : ℕ) : K :=
  ∏ l ∈ range k, low (z l) (i.testBit l)

theorem final_coeff (γ : Fin d → K) (i : Fin n) :
    coeff (extend γ) d i = eqWeight γ (bits i) := by
  rw [coeff,← Fin.prod_univ_eq_prod_range,eqWeight]
  refine prod_congr rfl fun j _ => ?_
  rw [extend,dite_eq_left j.isLt]
  rfl

theorem first_half (z : Fn) (i : ℕ) (h : i < 2^n) :
    coeff z (n+1) i = coeff z n i - coeff z n i * z n := by
  rw [coeff,prod_range_succ,Nat.testBit_eq_false_of_lt h]
  change coeff z n i * (1-z n) = _
  rw [mul_sub,mul_one]

theorem second_half (z : Fn) (i : ℕ) (h : i < 2^n) :
    coeff z (n+1) (i+2^n) = coeff z n i * z n := by
  rw [coeff,prod_range_succ,Nat.add_comm i,Nat.testBit_two_pow_add_eq,Nat.testBit_eq_false_of_lt h]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have eq := Nat.testBit_mod_two_pow (i+2^n) n j
  rw [Nat.add_mod_right,Nat.mod_eq_of_lt h,decide_eq_true (mem_range.mp hj),Bool.true_and] at eq
  rw [Nat.add_comm,← eq]

def vals (n : ℕ) (f : Fn) (i : ℕ) : V := if i < n then .custom (f i) else .empty

def arr (n : ℕ) (f : Fn) : V := .vector n (vals n f)

def partialRow (n : ℕ) (f : Fn) (z : K) (k i : ℕ) :=
  if i < n then
    if i < k then f i - f i * z else f i
  else
    if i - n < k then f (i-n) * z else 0

def partialCells (n : ℕ) (f : Fn) (z : K) (k : ℕ) :=
  vals (n*2) (partialRow n f z k)

theorem full_row (z : Fn) (n : ℕ) :
    partialCells (2^n) (coeff z n) (z n) (2^n) = vals (2^(n+1)) (coeff z (n+1)) := by
  rw [pow_succ]
  funext i
  by_cases lt : i < 2^n*2
  · simp only [partialCells,vals,lt,ite_true]
    by_cases h : i < 2^n
    · simp [first_half z i h,partialRow,h]
    · have hi : i-2^n < 2^n := by omega
      have id := second_half z _ hi
      rw [Nat.sub_add_cancel (Nat.le_of_not_lt h)] at id
      simp [partialRow,h,hi,id]
  · simp [partialCells,vals,lt]

def put (f : ℕ → V) (i : ℕ) (x : K) (j : ℕ) : V :=
  if j = i then .custom x else f j

theorem old_value (f : Fn) (z : K) (i : ℕ) (h : i < n) :
    partialCells n f z i i = .custom (f i) := by
  simp [partialCells,vals,partialRow,h,show i < n*2 by omega]

theorem two_stores (f : Fn) (z : K) (i : ℕ) (h : i < n) :
    put (put (partialCells n f z i) (i+n) (f i*z)) i (f i - f i*z) =
      partialCells n f z (i+1) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [put,partialCells,vals,partialRow,h,show i < n*2 by omega]
  by_cases hu : j = i+n
  · subst j
    simp [put,partialCells,vals,partialRow,show n ≠ 0 by omega,show i+n < n*2 by omega]
  have same : j < i + 1 ↔ j < i := by omega
  by_cases lo : j < n
  · simp [put,hj,hu,partialCells,vals,partialRow,lo,same]
  · have upper : j-n < i+1 ↔ j-n < i := by omega
    simp [put,hj,hu,partialCells,vals,partialRow,lo,upper]

end Expansion

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
