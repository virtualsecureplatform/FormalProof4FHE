module
public import FormalProof4FHE.HasteBoots.WhirHonestFoldJoint
public import FormalProof4FHE.HasteBoots.WhirHonestStagePairBound
public import FormalProof4FHE.HasteBoots.WhirAdaptiveStage

@[expose] public section
/-! Totalize the stage reader with zero rows off the eligible prefixes.
Only the proof uses this reader. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFoldGuard
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirStageWire
open WhirStageReader (Spec read lengthAt)
open WhirHonestFoldReader (Reader Known)
open WhirHonestStagePairBound (Correct)
open WhirAdaptiveMemory (Available)
open WhirAdaptiveStage (actual)
open WhirOtp (Memory)
open WhirJointBatch (main Joint)
open scoped Classical
noncomputable section
variable {X S R : Type} {g r a t : ℕ}

def blank (b : Batch r t) : Batch r t :=
  { b with init := (0,WhirOtp.pad b.mem b.offset,0), word := 0, deep := 0
           pkt := { b.pkt with claims := fun _ _ => ⟨0,[]⟩ } }

private theorem zero (b : Batch r t) (i : Fin r) :
    unmasked (blank b) i = 0 := by
  simp [blank,unmasked,masked,WhirLiftBatch.unblind,WhirAuxLinear.combine,
    WhirOtp.rowPad,terms,WhirOtp.eval,i.isLt]

variable (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (pr ctx : Digest) (index : ℕ) (cfg : WhirOodBinding.Config 15 2 13 106 a)
    (reader : Reader pr X) {width : X → ℕ} (spec : ∀ x, Spec (width x) r)

def guarded (w : World) (x : X) (mem : Memory) (pre : Input) :=
  if Known reader w pre x ∧ Available step start q pr ctx index cfg w pre mem then
    actual (read (spec x) pr) mem pre
  else blank (read (spec x) pr pre)

theorem bound :
    ∃ e : Set World, law e ≤ WhirAdaptiveJoint.budget q 20 ∧
      ∀ w ∉ e, ∀ x mem (groups : WhirDeltaParent.Parent → WhirLiftCache.Groups g r),
      Correct groups step start q pr ctx index cfg (spec x) w →
      WhirStageTrial.Safe groups step start q pr ctx index cfg
        (plan (lengthAt (spec x) pr) (guarded step start q pr ctx index cfg reader spec w x mem))
        (parser (spec x).book (spec x).j) (back (spec x).shape pr) (builder pr (spec x).book) w := by
  let L := fun x => lengthAt (spec x) pr
  let rd := fun x => read (spec x) pr
  obtain ⟨e,se,ok⟩ := WhirHonestFoldJoint.main_sound step start pr reader L q ctx index cfg r
    (fun x => (plan (L x) (rd x)).w) (fun x => (plan (L x) (rd x)).alpha)
    (fun x pre a => (plan (L x) (actual (rd x) a)).init pre)
    (fun x pre i a => (plan (L x) (actual (rd x) a)).rows pre i)
  refine ⟨e,se,?_⟩
  intro w out x mem groups correct
  refine ⟨correct,?_⟩
  intro pre last suffix post final coeff h k len runs d1 d2
  by_cases eligible : Known reader w pre x ∧ Available step start q pr ctx index cfg w pre mem
  · simpa only [plan,guarded,ite_eq_left eligible,actual,rd] using
      ok w out x pre last suffix post final coeff h k len eligible.1 runs d1 d2 mem eligible.2
  · intro v inner
    obtain ⟨_,_,_,_,hit,_⟩ := inner
    refine ⟨_,hit,?_⟩
    intro y hy
    have eq : y = 0 := by
      rcases hy with rfl | ⟨i,rfl⟩
      · simp only [plan,guarded,ite_eq_right eligible,blank,WhirLiftBatch.unblind,sub_self]
        rfl
      · dsimp only [v]
        rw [plan_row]
        simp only [guarded,ite_eq_right eligible,zero]
    rw [eq]
    exact ⟨0,by simp,by rw [map_zero]; rfl,fun _ _ => by simp⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestFoldGuard
