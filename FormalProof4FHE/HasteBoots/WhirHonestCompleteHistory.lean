module
public import FormalProof4FHE.HasteBoots.WhirHonestCompletePBS

@[expose] public section
/-! Charge an adaptive schedule with stage sampling followed by a main mining program. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteHistory
open InputIndexedOracle NativeTranscript
open OracleProgram (Program)
open WhirSharedMachine (shared history)
open WhirHonestCompleteFinal (logOf)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestCompleteCoverage (exposure)
open WhirHonestQuerySchedule (Job stage)
open WhirFixedAssignment (Fixed)
noncomputable section

variable {A C : Type} {B : A → Type} (w : World) (p : Program A) (f : (a : A) → Program (B a)) (g : (a : A) → B a → Program C)

def schedule := OracleProgram.bind p fun a => OracleProgram.bind (f a) (g a)

def log {D : Type} (prog : Program D) :=
  (OracleProgram.run prog (shared w)).run.2

theorem full :
    log w (schedule p f g) =
      log w p ++ (log w (f (value p w)) ++ log w (g (value p w) (value (f (value p w)) w))) := by
  unfold log schedule value
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,
    OracleProgram.run_bind,ObservationReplay.run_bind]

theorem included (le : cost p w + (cost (f (value p w)) w +
    cost (g (value p w) (value (f (value p w)) w)) w) ≤ 2^46) :
    (log w (f (value p w))).Sublist (logOf (schedule p f g) w) ∧
    (log w (g (value p w) (value (f (value p w)) w))).Sublist (logOf (schedule p f g) w) := by
  have length : (log w (schedule p f g)).length ≤ 2^46 := by
    rw [full,List.length_append,List.length_append]
    exact le
  have eq : logOf (schedule p f g) w = log w (schedule p f g) := by
    unfold log at length
    unfold logOf history log
    rw [OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data _ _ _).1,
      List.take_of_length_le length]
  rw [eq,full]
  exact ⟨(List.sublist_append_left _ _).trans (List.sublist_append_right _ _),
    (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)⟩

variable (u : Fixed) (pick : Program (Job u))
    (mine : (j : Job u) → Option (WhirHonestPackageRun.Output (WhirHonestQuerySchedule.fixed u j)) →
      Program C)

def both := schedule pick (stage u) mine

theorem adaptive (before : cost pick w ≤ 2^44)
    (sample : (u.base.rl + u.base.rr + 8) * (u.base.fuel+3) ≤ 2^45)
    (after : ∀ j o, cost (mine j o) w ≤ 2^29) :
    let j := value pick w
    let out := value (stage u j) w
    exposure w u j (logOf (both u pick mine) w) ∧
      (log w (mine j out)).Sublist (logOf (both u pick mine) w) := by
  intro j out
  have stageLe : cost (stage u j) w ≤ 2^45 :=
    (WhirHonestStageRisk.packageCost u.base.d u.base.fuel (shared w) u.aux
      (WhirHonestQuerySchedule.plan u j)).trans sample
  exact included w pick (stage u) mine
    ((Nat.add_le_add before (Nat.add_le_add stageLe (after _ _))).trans (by decide))

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteHistory
