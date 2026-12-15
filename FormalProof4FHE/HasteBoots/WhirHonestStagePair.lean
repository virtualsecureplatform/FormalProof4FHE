module
public import FormalProof4FHE.HasteBoots.WhirHonestRoutes
public import FormalProof4FHE.HasteBoots.WhirHonestStageFailure

@[expose] public section
/-! Run both stage samplers with one world and one observation log. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStagePair
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirStageReader (Spec Message Branch pre)
open WhirHonestStageSampler (Plan generate)
open WhirHonestLoop (Run parts done pure_run)
open WhirForkExecution (Check next)
open WhirHonestStageFailure (Failure success)
open WhirHonestStageReplay (Reads)
open WhirHonestStageRun (Emitted)
open WhirHonestRoutes (Compatible)
open WhirHonestStageInputs (Prover)
open WhirSharedMachine (shared)
noncomputable section

variable {p q r t : ℕ} {l : Spec p r} {z : Spec q t} (pr : Digest) (fuel : ℕ)
    (a : Memory) (x : Plan l) (y : Plan z)
    {w : World} {obs : List Observation}

def both : Check (Message l × Message z) :=
  next (generate l pr fuel a x) fun b =>
  next (generate z pr fuel a y) fun d =>
  .pure (some (b,d))

theorem split {b : Message l} {d : Message z} :
    Run w (both pr fuel a x y) (b,d) obs ↔
      ∃ left right, Run w (generate l pr fuel a x) b left ∧
        Run w (generate z pr fuel a y) d right ∧ obs = left ++ right := by
  unfold both
  constructor
  · intro h
    obtain ⟨b',left,_,hb,h',rfl⟩ := parts h
    obtain ⟨d',right,_,hd,h'',rfl⟩ := parts h'
    obtain ⟨eq,rfl⟩ := done h''
    cases eq
    exact ⟨left,right,hb,hd,by rw [List.append_nil]⟩
  · rintro ⟨left,right,hb,hd,rfl⟩
    have eq := List.append_nil right
    rw [← eq]
    exact WhirHonestLoop.join hb (WhirHonestLoop.join hd (pure_run _ _))

theorem succeeds :
    (∃ out log, Run w (both pr fuel a x y) out log) ↔
      ¬ Failure pr fuel w l a x ∧ ¬ Failure pr fuel w z a y := by
  rw [← success,← success]
  constructor
  · rintro ⟨⟨b,d⟩,log,h⟩
    obtain ⟨left,right,hb,hd,_⟩ := (split pr fuel a x y).mp h
    exact ⟨⟨b,left,hb⟩,d,right,hd⟩
  · rintro ⟨⟨b,left,hb⟩,⟨d,right,hd⟩⟩
    exact ⟨(b,d),_,(split pr fuel a x y).mpr ⟨left,right,hb,hd,rfl⟩⟩

theorem truthful {out} (run : Run w (both pr fuel a x y) out obs) :
    ObservationReplay.Agrees (shared w) obs := by
  have ok := (OracleProgram.run_replay (both pr fuel a x y)).truthful (shared w)
  unfold Run at run
  rw [run] at ok
  exact ok

variable {s k : WhirLookupRegistration.Setup} {n m i j : ℕ}
    {c : WhirGkrLayout.Chain s n m} {e : WhirGkrLayout.Chain k i j}
    {f : WhirGkrTerminal.Data s} {g : WhirGkrTerminal.Data k}
    {L : Spec f.shape.extra r} {Z : Spec g.shape.extra t}

theorem emitted (left : Plan L) (right : Plan Z) (b : Branch c f L) (d : Branch e g Z)
    (u : Prover s r) (v : Prover k t)
    (run : Run w (both pr fuel a left right) (b.payload,d.payload) obs)
    (bl : Reads L pr fuel obs (pre L b.payload)) (dr : Reads Z pr fuel obs (pre Z d.payload))
    (bu : left.src.v = u.plan.v) (dv : right.src.v = v.plan.v)
    (cl : Compatible L.book left.src) (cr : Compatible Z.book right.src) :
    Emitted pr fuel a b u w obs ∧ Emitted pr fuel a d v w obs := by
  obtain ⟨xs,ys,hb,hd,rfl⟩ := (split pr fuel a left right).mp run
  exact ⟨⟨⟨left,xs,hb,List.sublist_append_left _ _,bu,
    WhirHonestRoutes.consistent _ _ _ _ cl⟩,bl⟩,
    ⟨⟨right,ys,hd,List.sublist_append_right _ _,dv,
    WhirHonestRoutes.consistent _ _ _ _ cr⟩,dr⟩⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStagePair
