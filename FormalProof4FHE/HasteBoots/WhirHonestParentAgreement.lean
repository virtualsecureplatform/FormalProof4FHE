module
public import FormalProof4FHE.HasteBoots.WhirHonestJointOod

@[expose] public section
/-! A reference circuit need only give the same stage data on the
realized parent and wire. Other branches of the public functions may differ. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestParentAgreement
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirForkVerifier (Wire Output stage inst verify pipeline)
open WhirForkPath (Public)
open WhirForkExecution (Check next)
open WhirAuxFork (Parent)
open WhirRepresentative (Geometry step setup empty final Reached)
open WhirCausalTrace (prog)
open WhirContinuation (Trace)
open WhirSharedMachine (shared history)
open OracleProgram (run)
noncomputable section

variable {n m k g : ℕ} [NeZero k] (pr : Digest) (pub other : Public n m k)
    (z : Geometry g) (q fuel : ℕ) (init : Check (Parent × Wire k))
    (a : Parent) (p : Wire k)

def Agree :=
  pub.ctx = other.ctx ∧ ∀ batch lin fold, stage pub a p batch lin fold = stage other a p batch lin fold

theorem local_data (ctx : pub.ctx = other.ctx) (c : pub.circuit a = other.circuit a)
    (br : pub.br a = other.br a) (ks : pub.ks a = other.ks a) : Agree pub other a p := by
  refine ⟨ctx,?_⟩
  intros
  simp only [stage,c,br,ks]

theorem verifier (eq : Agree pub other a p) :
    verify pr pub a p fuel = verify pr other a p fuel := by
  simp only [verify,inst,eq.1,eq.2]

theorem continuation (eq : Agree pub other a p) (o : Output k) :
    WhirRepresentative.run pr pub q fuel (empty z) a p o =
      WhirRepresentative.run pr other q fuel (empty z) a p o := by
  rw [WhirHonestJointOod.same_run pr q z pub other]
  simp only [WhirRepresentative.run,inst,eq.1,eq.2]

private theorem branch {A B : Type} (before : Check A) (f h : A → Check B) (u : World)
    (x : A) (hx : (run before (shared u)).run.1 = some x) (same : f x = h x) :
    (run (next before f) (shared u)).run = (run (next before h) (shared u)).run := by
  simp only [next,OracleProgram.run_bind,ObservationReplay.run_bind,hx,same]

theorem execution {u : World} {o : Output k} {tr : Trace}
    (eq : Agree pub other a p) (hit : Reached z pr pub q fuel init u a p o tr) :
    (run (prog pr pub z q fuel init) (shared u)).run =
      (run (prog pr other z q fuel init) (shared u)).run := by
  let after := fun a p o => next (WhirRepresentative.run pr pub q fuel (empty z) a p o)
    fun _ => .pure (some ())
  have h := (WhirForkVerifier.segment pr pub q init fuel after u a p o hit.1).1.1
  unfold prog WhirRepresentative.program pipeline
  apply branch _ _ _ _ _ h
  simp only [verifier pr pub other fuel a p eq,continuation pr pub other z q fuel a p eq]

theorem transfer {u : World} {o : Output k} {tr : Trace}
    (eq : Agree pub other a p) (hit : Reached z pr pub q fuel init u a p o tr) :
    Reached z pr other q fuel init u a p o tr ∧
      final z pr pub q fuel init u = final z pr other q fuel init u := by
  have same := execution pr pub other z q fuel init a p eq hit
  refine ⟨⟨?_,?_⟩,WhirPrefixCongruence.cache_same q (congrArg Prod.snd same)⟩
  · apply (WhirPrefixCongruence.done q _).mpr
    rw [← same]
    exact (WhirPrefixCongruence.done q _).mp hit.1
  · rw [← continuation pr pub other z q fuel a p eq]
    exact hit.2

end
end FormalProof4FHE.HasteBoots.WhirHonestParentAgreement
