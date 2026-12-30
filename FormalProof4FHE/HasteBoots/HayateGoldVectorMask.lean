module
public import FormalProof4FHE.HasteBoots.HayateGoldVectorReduce

@[expose] public section
/-! Pack the eight comparison results into a byte, with lane zero in
the least significant bit. Bitwise OR per mask gives logical OR per lane. -/
namespace FormalProof4FHE.HasteBoots.HayateGoldSix.Simd

open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

abbrev Lane := Fin 8
abbrev Reg := Lane → U

def pack : ℕ → (ℕ → Bool) → ℕ
  | 0,_ => 0
  | n+1,f => 2*pack n (fun i => f (i+1)) + if f 0 then 1 else 0

theorem pack_bound (n : ℕ) (f : ℕ → Bool) : pack n f < 2^n := by
  induction n generalizing f with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [pack,pow_succ]
    have h := ih (fun i => f (i+1))
    split <;> omega

theorem test_pack (n : ℕ) (f : ℕ → Bool) (i : ℕ) (lt : i < n) :
    (pack n f).testBit i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [pack]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      cases f 0 <;> simp
    | succ i =>
      rw [Nat.testBit_succ]
      have e : (2*pack n (fun j => f (j+1)) + if f 0 then 1 else 0) / 2 =
          pack n (fun j => f (j+1)) := by split <;> omega
      rw [e]
      exact ih (fun j => f (j+1)) i (by omega)

def mask (f : Lane → Bool) := pack 8 (fun j => if h : j < 8 then f ⟨j,h⟩ else false)

theorem mask_lt (f : Lane → Bool) : mask f < 256 := pack_bound 8 _

theorem test_mask (f : Lane → Bool) (i : Lane) :
    (mask f).testBit i.val = f i := by
  rw [mask,test_pack _ _ _ i.isLt,dite_eq_left i.isLt]

theorem test_or (f g : Lane → Bool) (i : Lane) :
    (mask f ||| mask g).testBit i.val = (f i || g i) := by
  rw [Nat.testBit_or,test_mask,test_mask]

def dup (x : U) : Reg := fun _ => x
def zip (op : U → U → U) (a b : Reg) : Reg := fun i => op (a i) (b i)
def compare (op : U → U → Bool) (a b : Reg) := mask fun i => op (a i) (b i)
def select (op : U → Bool → U → U → U) (x : Reg) (m : ℕ) (a b : Reg) : Reg :=
  fun i => op (x i) (m.testBit i.val) (a i) (b i)

end
end FormalProof4FHE.HasteBoots.HayateGoldSix.Simd
