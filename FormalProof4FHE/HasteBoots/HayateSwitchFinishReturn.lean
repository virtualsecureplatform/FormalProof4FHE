module
public import FormalProof4FHE.HasteBoots.HayateSwitchFinishCombine

@[expose] public section
/-! Termination of the extracted consuming call and its returned vector. -/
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


def returned : Frame := ⟨99,[(0,arr w.k (w.total w.cs.length))],()⟩

theorem leave_sums : Path (w.powers w.cs.length) 6 w.returned := by
  let n := w.cs.length
  let e := w.powers n 58 [(100,.absent)]
  have take : Path (w.powers n) 1 e := by
    intro b
    let m := (w.powers n).before vm Code.finish b 0
    change Code.Entry.has _ (Code.resume 100 58 (if n < n then
      some (.present (w.allSums n),m.write 99 (.iter n w.allSums (n+1))) else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact take.trans (k := 5) fun _ => ⟨rfl,rfl,rfl,trivial⟩

def steps := 3+4*w.k+7+w.termCost*w.ts.length+11+w.sumCost*w.cs.length+6

theorem path (ok : w.Fits) : Path w.initial w.steps w.returned :=
  (((w.scale_path.trans (w.all_terms _ ok le_rfl)).trans w.dispatch).trans
    (w.all_sums _ le_rfl)).trans w.leave_sums

def execute := Code.evaluate sourceVM Code.finish (w.steps+1) [w.input]

theorem execute_eq (ok : w.Fits) :
    w.execute = some (arr w.k (w.total w.cs.length)) := by
  have init : w.initial.has (.atBlock 0 (Code.args [w.input] ())) := ⟨rfl,rfl,rfl,trivial⟩
  obtain ⟨b,eq⟩ := Code.Entry.restart init
  obtain ⟨c,last⟩ := Code.Entry.restart (w.path ok b)
  rw [execute,sourceVM_eq]
  unfold Code.evaluate Code.eval Code.invoke
  rw [eq,Machine.run_add,last]
  rfl

theorem total_eq (j : ℕ) :
    w.total w.cs.length j = w.x*w.f j + sumTerms w.ts j + geo w.us j := by
  rw [total,List.take_length,cs,series_eq,Pi.add_apply,result,List.take_length,scaled,mul_comm]

end Work

end Finish

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
