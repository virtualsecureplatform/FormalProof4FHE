module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitRegion

@[expose] public section
/-! All indices for the release loop. This includes the 8-bit level
and the right shift used to get the number of parents. -/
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

namespace Walk
open Layout

def lo (d k : ℕ) := ((sub d (k+1)+1)%2^64)%256
def width (k : ℕ) := (1 <<< ((k+1)%64))%2^64
def half (k : ℕ) := width k >>> (1%64)
def dest (d k : ℕ) := (Layout.base d (k+1)+width k)%2^64
def stop (d k : ℕ) := (dest d k+half k)%2^64

variable {k d : ℕ}

theorem lo_eq (le : k+1 ≤ d) (hi : d < 32) :
    lo d k = level d k := by
  rw [lo,sub_eq le (by omega),level,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem width_eq (h : k < 31) : width k = 2^(k+1) := by
  rw [width,Nat.mod_eq_of_lt (show k+1 < 64 by omega),Nat.shiftLeft_eq,one_mul,
    Nat.mod_eq_of_lt (show 2^(k+1) < 2^64 from Nat.pow_lt_pow_right (by decide) (by omega))]

theorem half_eq (h : k < 31) : half k = 2^k := by
  rw [half,width_eq h,Nat.shiftRight_eq_div_pow,pow_succ]
  exact Nat.mul_div_cancel _ (by decide)

theorem dest_eq (le : k+1 ≤ d) (hi : d < 32) :
    dest d k = Layout.base d k := by
  have room := within (show k ≤ d by omega)
  have upper := (Nat.le_add_right _ _).trans_lt (room.trans_lt (fits hi))
  rw [dest,width_eq (by omega),Layout.next le,Nat.mod_eq_of_lt upper]

theorem stop_eq (le : k+1 ≤ d) (hi : d < 32) :
    stop d k = Layout.base d k + 2^k := by
  rw [stop,dest_eq le hi,half_eq (by omega),
    Nat.mod_eq_of_lt ((within (show k ≤ d by omega)).trans_lt (fits hi))]

def label : V := fields []

def head (d h : ℕ) (f : Store) : Frame :=
  ⟨1,[(1,Code.borrow p),(2,.word d),(3,label),(4,.word (Layout.base d h)),
      (5,.word h),(slot,.vector (slots d) f)],()⟩

def indexed (d k : ℕ) (f : Store) : Frame :=
  ⟨5,[(1,Code.borrow p),(2,.word d),(3,label),(5,.word (k+1)),(8,.word (level d k)),
      (13,.word (2^(k+1))),(15,.word (2^k)),(17,.word (Layout.base d k)),
      (24,.custom (.slice slot (Layout.base d (k+1)) (2^(k+1)+2^k))),
      (slot,.vector (slots d) f)],()⟩

theorem index (w : Writer) (f : Store) (le : k+1 ≤ d) (hi : d < 32) :
    Path (vm w) p (head d (k+1) f) 2 (indexed d k f) := by
  intro b
  let e := head d (k+1) f
  let m := e.before (vm w) p b 1
  change (indexed d k f).has (Code.resume 24 5
    ((atRange slot (.vector (slots d) f) (Layout.base d (k+1)) (stop d k)).map (·,m)))
  rw [stop_eq le hi,borrow_eq le]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,congrArg Cell.word (lo_eq le hi),
    congrArg Cell.word (width_eq (by omega)),congrArg Cell.word (half_eq (by omega)),
    congrArg Cell.word (dest_eq le hi),rfl,rfl,trivial⟩

end Walk

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
