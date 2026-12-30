module
public import FormalProof4FHE.HasteBoots.HayateSwitchDotStep

@[expose] public section
/-! Start at the actual range selected by min(start + TILE, n).
The inner loop accumulates a difference of two prefix sums. The
final partial tile needs the same invariant as a complete one. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

namespace Dot
open Source.Code (Entry Path Total)

namespace Task

variable (t : Task) (start last : ℕ) (acc : V)

def upto (j : ℕ) := ∑ i ∈ Finset.range j, value (t.a i) * value (t.b i)
def next (start : ℕ) := min (start+2^20) t.limit

theorem beginTile (lt : start < t.limit) (fit : t.limit ≤ 2^63) :
    Path vm body (t.outer start acc) 5 (t.inner start (t.next start) start acc empty) := by
  intro b
  let e := t.outer start acc
  let m := e.before vm body b 0
  have h : vm.run body (e.start b) 1 =
      .atBlock (if decide (start < t.limit) then 10 else 11) m := rfl
  rw [decide_eq_true lt] at h
  rw [show 5 = 1+4 from rfl,Machine.run_add,h]
  refine ⟨rfl,rfl,?_,rfl,?_,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · change Cell.word (min ((start+2^20)%2^64) t.limit) = Cell.word (t.next start)
    rw [Nat.mod_eq_of_lt (by omega)]
    rfl
  · change iter start (min ((start+2^20)%2^64) t.limit) = iter start (t.next start)
    rw [Nat.mod_eq_of_lt (by omega)]
    rfl

theorem step (i : ℕ) (s : Buffer) (lt : i < last) (le : last ≤ t.limit) :
    Path vm body (t.inner start last i acc s) 6
      (t.inner start last (i+1) acc (mac s (t.a i) (t.b i))) := by
  have ha := lt.trans_le (le.trans (min_le_left _ _))
  have hb := lt.trans_le (le.trans (min_le_right _ _))
  exact (((t.select start last i acc s lt).trans (t.checkA start last i acc s ha)).trans
    (t.checkB start last i acc s ha hb)).trans (t.write start last i acc s hb)

theorem loop (d : ℕ) (le : start+d ≤ last) (cap : d ≤ 2^20) (bound : last ≤ t.limit) :
    ∃ s, Path vm body (t.inner start last start acc empty) (d*6)
      (t.inner start last (start+d) acc s) ∧
      Represents s d (t.upto (start+d) - t.upto start) := by
  induction d with
  | zero =>
    rw [Nat.add_zero,sub_self]
    exact ⟨empty,fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,empty_ok⟩
  | succ d ih =>
    obtain ⟨s,run,ok⟩ := ih (by omega) (by omega)
    rw [show start+(d+1) = start+d+1 by omega,Nat.succ_mul]
    refine ⟨_,run.trans (t.step start last acc _ s (by omega) bound),?_⟩
    have h := ok.next (by omega) (t.a (start+d)) (t.b (start+d))
    rw [show t.upto (start+d+1) = t.upto (start+d) +
        value (t.a (start+d))*value (t.b (start+d)) from Finset.sum_range_succ _ _]
    rw [add_sub_right_comm]
    exact h

def done (out : Sextic) : Entry Unit Unit :=
  ⟨25,(14,.word last)::(41,row out)::(t.outer start acc).live,()⟩

theorem finish (s : Buffer) :
    Path vm body (t.inner start last last acc s) 3 (t.done start last acc (output s)) := by
  intro b
  let e := t.inner start last last acc s
  let m := e.before vm body b 0
  have h : vm.run body (e.start b) 1 = Code.resume 24 20
      (if last < last then some (.present (.word last),m.write 23 (iter (last+1) last))
       else some (.absent,m)) := by rfl
  rw [ite_eq_right (lt_irrefl last)] at h
  rw [show 3 = 1+2 from rfl,Machine.run_add,h]
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,trivial⟩
  change row (output (read (pack s))) = row (output s)
  rw [read_pack]

end Task

end Dot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
