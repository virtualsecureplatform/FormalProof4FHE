module
public import FormalProof4FHE.HasteBoots.HayateMeter
public import FormalProof4FHE.HasteBoots.HayateCallBudget

@[expose] public section
/-!
# The call counter and the actual book

The instrumented run preserves all original state, successful or
otherwise. It reads exactly the same sequence of byte streams.
-/
namespace FormalProof4FHE.HasteBoots.HayateMeterRun

open HayateMeter (tag counted)
open HayateArchive (book)
open HayateReference (finish)
open InputIndexedOracle (World)
open HayateCommands (Command Mode Driver program verifier)
open HayateReaderProgram (Step atStep)
open HayateXofReader (run)
open HayateQueryLog (count)
open scoped Classical
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

variable {S : Type} (m : ℕ) (w : World)

variable (d : Driver S) (s : Option (Mode S)) (j : ℕ)

local notation "old" => verifier m d
local notation "meter" => verifier m (counted d)
local notation "first" => (s.map (tag 0))

theorem state :
    run meter w first j = (run old w s j).map (tag (count old w s j)) := by
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [HayateQueryLog.succ,verifier,verifier,HayateReaderProgram.step,HayateReaderProgram.step]
    unfold verifier at ih
    rw [ih,HayateMeter.advance]
    rfl

theorem request :
    (meter).ask j (run meter w first j) = (old).ask j (run old w s j) := by
  rw [state]
  exact HayateMeter.request ..

theorem log : book meter w first j = book old w s j := by
  induction j with
  | zero => rfl
  | succ i ih => rw [HayateArchive.next,HayateArchive.next,ih,request]

theorem accepts (verify : S → Prop) (reserve bound : ℕ) :
    finish (fun z => reserve + z.1 ≤ bound ∧ verify z.2) (run meter w first j) ↔
      reserve + count old w s j ≤ bound ∧ finish verify (run old w s j) := by
  rw [state]
  rcases run old w s j with _|(_|_) <;> simp only [Option.map_none,Option.map_some,tag,finish,
    and_false]

end
end FormalProof4FHE.HasteBoots.HayateMeterRun
