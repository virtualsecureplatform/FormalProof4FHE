module
public import FormalProof4FHE.HasteBoots.WhirHonestWireSampler
public import FormalProof4FHE.HasteBoots.WhirHonestWireSafety

@[expose] public section
/-! Only the actual pair of stage inputs needs to be framed. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWireCollector
open WhirHonestWireTrees (Good concat)
open WhirHonestWireKeys (join)
open WhirHonestWireStream (Front)
open WhirHonestPhaseReplay (collect log)
open WhirGroundQueries (answer)
open OracleProgram (Program)
open WhirHonestQuerySchedule (Job)
open WhirHonestQueryPhases (read task job)
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestQueryState (State collectState)
open WhirHonestQueryPhases (record initial trace capture)
open WhirHonestFixedSampling (Task)
open WhirJointQueries (Seed Nonce powInput)
open WhirLifetimeSearch (path)
open WhirMerkleCache (keys)
noncomputable section


variable {A B : Type} (w : World)

theorem pair {p : Program A} {f : A → Program B}
    (a : Good w p) (b : Good w (f (answer p w))) : Good w (collect p f) := by
  unfold Good collect
  rw [concat,concat]
  simp only [path,OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact join a b

theorem first (p : Program A) (f : A → Program B) :
    (answer (collect p f) w).1 = answer p w := by
  unfold answer collect
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run_bind,ObservationReplay.run_bind]
  rfl

theorem logged {p : Program A} (h : Good w p) : Good w (log p) := by
  unfold Good path log
  rw [WhirPreludeReplay.observed]
  exact h

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)


def Framed (j : Job u) := Front j.seed.br.head ∧ Front j.seed.ks.head

private theorem sampled (j : Job u) (h : Framed u j) :
    Good w (WhirHonestQuerySchedule.stage u j) :=
  WhirHonestWireSampler.package w _ _ _ _ h.1 h.2

private theorem produced (a : Task u) (h : Framed u
    (job u recipes space a (answer (trace u recipes space a) w).1)) :
    Good w (trace u recipes space a) := by
  unfold trace capture at h ⊢
  rw [first] at h
  apply pair
  · apply logged
    exact WhirHonestWireSampler.producer _ _ _ _ _ _ _ _ _ _
  · exact logged w (sampled w u _ h)

private theorem front (p : Program Roots)
    (h : Framed u (read u recipes space fields
      (answer (collect p (fun rs => trace u recipes space (task u recipes fields rs))) w)).1)
    (ok : Good w p) :
    Good w (collect p (fun rs => trace u recipes space (task u recipes fields rs))) := by
  have both {A B : Type} (p : Program A) (f : A → Program B) :
      answer (collect p f) w = (answer p w,answer (f (answer p w)) w) := by
    unfold answer collect
    rw [OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run_bind,ObservationReplay.run_bind]
    rfl
  rw [both] at h
  exact pair w ok (produced w u recipes space (task u recipes fields (answer p w)) h)

theorem clean (h : Framed u
    (read u recipes space fields (answer (collectState u recipes space aux l fields) w).1).1) :
    Good w (collectState u recipes space aux l fields) := by
  unfold collectState at h ⊢
  rw [first] at h
  apply pair
  · exact front w u recipes space fields (initial u recipes aux l) h
      (WhirHonestWireTrees.earlyInitial _ _ _ _ _)
  · exact WhirHonestWireTrees.schedule _ _ _ _ _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestWireCollector
