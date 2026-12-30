module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitCells

@[expose] public section
/-! The release depth, slot count and root lookup on a full binary tree.
The u32 and usize differences used here are nonnegative. -/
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
open Wire.Replay.Honest (root input)
open Source.Code (Entry Path Total)
namespace Commit

def globals : Bank Data
  | 65 => .word 64
  | _ => .empty

def counts : Action
  | 656,[.word n] => some (.word (64-n.size))
  | _,_ => none

def countVM : VM := ⟨globals,(Code.plain counts).call⟩
def depth (n : ℕ) := Code.evaluate countVM Code.treeDepth 3 [.word n]
def size (d : ℕ) := Code.evaluate countVM Code.treeSize 1 [.word d]
def slots (d : ℕ) := 2^(d+1)-1

def sub (a b : ℕ) := (a+2^64-b)%2^64

theorem sub_eq {a b : ℕ} (lo : b ≤ a) (hi : a < 2^64) : sub a b = a-b := by
  unfold sub
  omega

theorem depth_eq (d : ℕ) (hi : d < 63) : depth (2^d) = some (.word d) := by
  cases d with
  | zero => rfl
  | succ d =>
    let n := 2^(d+1)
    have one : 1 < n := Nat.one_lt_pow (by omega) (by decide)
    have fit : n < 2^64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have s : (n-1).size = d+1 := by
      have lower : d < (n-1).size := Nat.lt_size.mpr (by
        have : 0 < 2^d := Nat.pow_pos (by decide)
        unfold n
        rw [pow_succ]
        omega)
      exact Nat.le_antisymm (Nat.size_le.mpr (show n-1 < n by omega)) lower
    let m := Code.before countVM Code.treeDepth 0 [.word n] ()
    have entry : Code.invoke countVM Code.treeDepth 1 [.word n] () =
        .atBlock (if decide (n ≤ 1) then 1 else 2) m := rfl
    simp only [decide_eq_true_eq,ite_eq_right (not_le.mpr one)] at entry
    change Code.evaluate countVM Code.treeDepth 3 [.word n] = _
    rw [Code.evaluate,Code.eval,Code.invoke_add _ _ 1 2,entry]
    have e : countVM.run Code.treeDepth (.atBlock 2 m) 2 =
        .returned (.word (sub 64 (64-(sub n 1).size))) () := rfl
    rw [e,sub_eq one.le fit,s,sub_eq (Nat.sub_le _ _) (by decide),Nat.sub_sub_self (by omega)]
    rfl

theorem size_eq (d : ℕ) (hi : d < 63) : size d = some (.word (slots d)) := by
  have e : size d = some (.word (sub ((1 <<< ((d+1)%2^64%64))%2^64) 1)) := rfl
  have fit : 2^(d+1) < 2^64 := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [e,Nat.mod_eq_of_lt (show d+1 < 2^64 by omega),Nat.mod_eq_of_lt (show d+1 < 64 by omega),
    Nat.shiftLeft_eq,one_mul,Nat.mod_eq_of_lt fit,sub_eq (Nat.one_le_pow _ _ (by decide)) fit]
  rfl

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
