module
public import FormalProof4FHE.HasteBoots.HayateSwitchFinishStores

@[expose] public section
/-! Iterate through each low-bit-first tensor and exhaust the index ranges. -/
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

namespace Finish
variable {a : Setup} {j k : Fin 6} {d n : ℕ}

namespace Work
variable (w : Work)
variable (i j l : ℕ)

theorem cells (ok : w.Fits) (h : j < w.m) (le : l ≤ 2^j) :
    Path (w.loop i j 0) (8*l) (w.loop i j l) := by
  induction l with
  | zero => exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ l ih =>
    rw [Nat.mul_succ]
    exact (ih (Nat.le_of_succ_le le)).trans (w.step i j l ok h le)

theorem bit_end : Path (w.loop i j (2^j)) 3 (w.scan i (j+1)) := by
  let n := 2^j
  let e := w.onCell i j n 60 (w.row i j n) [(48,.absent)]
  have done : Path (w.loop i j n) 1 e := by
    intro b
    let m := (w.loop i j n).before vm Code.finish b 0
    change Code.Entry.has _ (Code.resume 48 60 (if n < n then
      some (.present (.word n),m.write 47 (.iter n Cell.word (n+1))) else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  refine done.trans (k := 2) fun _ => ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
  exact congrArg (arr w.k) (next_buf (w.t i) (w.temp i) j)

def costBits : ℕ → ℕ
  | 0 => 0
  | j+1 => costBits j + (4+8*2^j+3)

theorem bits (ok : w.Fits) (le : j ≤ w.m) :
    Path (w.scan i 0) (costBits j) (w.scan i j) := by
  induction j with
  | zero => exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ j ih =>
    exact (ih (Nat.le_of_succ_le le)).trans
      (((w.bit_start i j ok le).trans (w.cells i j _ ok le le_rfl)).trans (w.bit_end i j))

def expanded := w.onTerm i 52 (w.t i).value

theorem leave_bits (ok : w.Fits) : Path (w.scan i w.m) 3 (w.expanded i) := by
  let e := w.scan i w.m 46 [(35,.absent)]
  have done : Path (w.scan i w.m) 1 e := by
    intro b
    let m := (w.scan i w.m).before vm Code.finish b 0
    let f := pairAt (factors (w.t i))
    change Code.Entry.has _ (Code.resume 35 46 (if w.m < w.m then
      some (.present (f w.m),m.write 34 (.iter w.m f (w.m+1))) else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  refine done.trans (k := 2) fun _ => ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,trivial⟩
  change arr w.k (w.row i w.m 0) = arr w.k (w.t i).value
  rw [ok.pow]
  exact scratch _ _

theorem expand (ok : w.Fits) (h : i < w.ts.length) :
    Path (w.terms i) (7+costBits w.m+3) (w.expanded i) :=
  ((w.start_term i ok h).trans (w.bits i _ ok le_rfl)).trans (w.leave_bits i ok)

end Work

end Finish

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
