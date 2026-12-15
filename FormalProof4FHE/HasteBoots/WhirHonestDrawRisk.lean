module
public import FormalProof4FHE.HasteBoots.WhirHonestDrawSelector
public import FormalProof4FHE.HasteBoots.WhirHonestDrawCost

@[expose] public section
/-! First-read risk for the honest scalar draws through eta after a
bounded adaptive selection of the circuit, parent, memories and mask. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDrawRisk
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirSharedMachine (shared history)
open OracleProgram (Program run)
open WhirHonestDrawSelector (Task pick cost selected)
open WhirHonestDrawCost (budget total)
open WhirHonestDrawProgram (program actual succeeds exact_samples)
open WhirHonestDrawSearch (Safe risk)
open WhirHonestDraws (Samples)
noncomputable section

variable {n m k : ℕ} [NeZero k] (pr : Digest) (fuel : ℕ)
    (choose : Program (Task n m k)) (cap : ℕ)

def runAll := OracleProgram.bind choose fun t =>
  OracleProgram.bind (pick pr t) fun j => program pr fuel j

def limit (fuel cap k : ℕ) := cap + (cost + budget fuel k)

def good (w : World) (t : Task n m k) :=
  Samples pr t.ctx t.spec t.p t.a t.b t.d t.seed fuel w t.omega t.v

private theorem sublog {A B C : Type} (p : Program A) (f : A → Program B) (g : B → Program C)
    (w : World) (a : A) (b : B) (i j r : ℕ)
    (ha : (run p (shared w)).run.1 = a) (hb : (run (f a) (shared w)).run.1 = b)
    (hp : (run p (shared w)).run.2.length ≤ i)
    (hf : (run (f a) (shared w)).run.2.length = j)
    (hg : (run (g b) (shared w)).run.2.length ≤ r) :
    let prog := OracleProgram.bind p fun x => OracleProgram.bind (f x) g
    (run (g b) (shared w)).run.2.Sublist
      (history OracleProgramMachine.step (i+(j+r)) prog w).2 := by
  intro prog
  have eq : (run prog (shared w)).run.2 = (run p (shared w)).run.2 ++
      ((run (f a) (shared w)).run.2 ++ (run (g b) (shared w)).run.2) := by
    unfold prog
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,ha,hb]
  have size : (run prog (shared w)).run.2.length ≤ i+(j+r) := by
    rw [eq,List.length_append,List.length_append,hf]
    exact Nat.add_le_add hp (Nat.add_le_add_left hg _)
  unfold history
  rw [OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data prog (shared w) _).1,
    List.take_of_length_le size,eq]
  exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)

theorem covered (w : World) (le : (run choose (shared w)).run.2.length ≤ cap) :
    let t := (run choose (shared w)).run.1
    let j := actual pr w t.ctx t.spec t.p t.a t.b t.d t.seed t.omega t.v
    (run (program pr fuel j) (shared w)).run.2.Sublist
      (history OracleProgramMachine.step (limit fuel cap k) (runAll pr fuel choose) w).2 := by
  intro t j
  exact sublog choose (pick pr) (program pr fuel) w t j cap cost (budget fuel k)
    rfl (selected pr t w).1 le (selected pr t w).2 (total pr fuel (shared w) j)

theorem bound (positive : 0 < fuel) :
    law {w | (run choose (shared w)).run.2.length ≤ cap ∧
      ¬ good pr fuel w (run choose (shared w)).run.1} ≤ risk fuel (limit fuel cap k) := by
  refine (measure_mono ?_).trans (WhirHonestDrawSearch.bound pr fuel OracleProgramMachine.step
    (runAll pr fuel choose) (limit fuel cap k))
  rintro w ⟨le,bad⟩ ok
  apply bad
  let t := (run choose (shared w)).run.1
  apply (exact_samples pr fuel w t.ctx t.spec t.p t.a t.b t.d t.seed t.omega t.v).mp
  exact succeeds pr fuel _ w _ positive ok (covered pr fuel choose cap w le)

theorem fixed (positive : 0 < fuel) (t : Task n m k) :
    law {w | ¬ good pr fuel w t} ≤ risk fuel (limit fuel 0 k) := by
  refine (measure_mono ?_).trans (bound pr fuel (.pure t) 0 positive)
  intro w bad
  exact ⟨le_rfl,bad⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestDrawRisk
