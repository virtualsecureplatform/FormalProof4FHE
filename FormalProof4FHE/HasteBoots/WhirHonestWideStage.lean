module
public import FormalProof4FHE.HasteBoots.WhirHonestWideDimensions
import all FormalProof4FHE.HasteBoots.WhirHonestShortScalar

@[expose] public section
/-! Every accepted stage coefficient consumes a start, at least four candidate reads and two receipt observations. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWideStage
open InputIndexedOracle NativeTranscript WhirSharedMachine
open NativeRootMessage (Digest)
open NativeFieldVector (State execute advance initial driveExecute finishExecute)
open WhirForkExecution (Passed scalar Series)
open WhirStageExecution (coefficients)
open WhirRowSearch (draw)
open WhirGroupBudget (parts)
noncomputable section

private theorem reads (p fuel : ℕ) (st : State) (w : World) :
    st.remaining ≤ (execute p fuel st w).1.remaining + (execute p fuel st w).2.length := by
  induction fuel generalizing st with
  | zero => exact le_rfl
  | succ fuel ih =>
    rw [execute]
    split
    · exact le_rfl
    · let t := CanonicalTranscriptSampler.executePrefix p 1 st.phase w
      have length : t.2.length = 1 := by
        unfold t
        rw [CanonicalTranscriptSampler.executePrefix]
        split
        split <;> rfl
      have one : st.remaining ≤ (advance p st t.1).remaining + 1 := by
        unfold advance
        split <;> dsimp only <;> omega
      change st.remaining ≤ (execute p fuel (advance p st t.1) w).1.remaining +
        (t.2 ++ (execute p fuel (advance p st t.1) w).2).length
      rw [List.length_append,length]
      have := ih (advance p st t.1)
      omega

private theorem completed (p fuel : ℕ) (tr : Transcript) (tag : Input) (w : World)
    (ok : ¬ ∃ st, (OracleProgram.run (NativeFieldVector.request p fuel tr tag 4) w).run.1 =
      .suspended st) :
    7 ≤ (OracleProgram.run (NativeFieldVector.request p fuel tr tag 4) w).run.2.length := by
  rw [NativeFieldVector.run_request] at ok ⊢
  let s := initial (beginField tr tag p 4).run.1 4
  have done : (execute p fuel s w).1.remaining = 0 := by
    by_contra no
    apply ok
    change ∃ st, (finishExecute w (execute p fuel s w).1).1 = .suspended st
    rw [finishExecute,ite_eq_right no]
    exact ⟨_,rfl⟩
  have size := reads p fuel s w
  rw [done,zero_add] at size
  change 4 ≤ _ at size
  change 7 ≤ (_ :: ((execute p fuel s w).2 ++ (finishExecute w (execute p fuel s w).1).2)).length
  have receipt : (finishExecute w (execute p fuel s w).1).2.length = 2 := by
    rw [finishExecute,ite_eq_left done]
    rfl
  rw [List.length_cons,List.length_append,receipt]
  omega

variable {pr : Digest} {fuel r : ℕ} {w : World} {log : List Observation}

theorem scalarFloor {tag pre : Input} {x : Input × WhirGoldFour.K}
    (h : Passed w log (scalar pr fuel tag pre) x) : 7 ≤ log.length := by
  refine le_trans ?_ h.2.length_le
  rw [WhirHonestShortScalar.scalarLog]
  apply completed NativeFields.goldilocksModulus fuel
    (NativeExtensionRequest.prepare (TypedFieldRequest.prepare ⟨pre,pr⟩ .scalar) 4 7) tag (shared w)
  intro bad
  exact Option.some_ne_none x (h.1.symm.trans ((WhirGateFailure.exhausted pr fuel w tag pre).mpr bad))

theorem chain {pre : Input} {out : Series r}
    (h : Passed w log (coefficients pr fuel r pre) out) : 7*r ≤ log.length := by
  induction r generalizing pre log with
  | zero => simp
  | succ r ih =>
    rw [coefficients] at h
    obtain ⟨_,_,_,a,b,len⟩ := parts h
    obtain ⟨_,c,_⟩ := WhirForkExecution.split b
    have head := scalarFloor a
    have := ih c
    omega

theorem stage {p : ℕ} {spec : WhirStageReader.Spec p r} {msg : WhirStageReader.Message spec}
    (h : WhirStageAudit.Draws pr fuel spec msg w log) : 7*r ≤ log.length := by
  obtain ⟨_,_,s⟩ := WhirForkExecution.split h.1
  obtain ⟨_,_,t⟩ := WhirForkExecution.split s
  obtain ⟨_,c,_⟩ := WhirForkExecution.split t
  exact chain c

theorem accepted (c : WhirLogSelection.Case)
    (ok : WhirHonestWireLift.Passed c w) :
    7*c.rl ≤ c.budget ∧ 7*c.rr ≤ c.budget := by
  let _ := c.nz
  obtain ⟨⟨a,p,o⟩,yes⟩ := Option.ne_none_iff_exists'.mp ok
  obtain ⟨_,_,_,_,⟨left,right⟩,_⟩ := WhirPointwiseAudit.deterministic c.l c.z c.pow18 c.d c.budget
    c.fuel c.attempts c.mode c.reg c.ctx c.left c.right c.x c.y c.lc c.rc w a p o yes
  exact ⟨(stage left).trans (OracleMachineExposure.log_length_le _ _ _ _),
    (stage right).trans (OracleMachineExposure.log_length_le _ _ _ _)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestWideStage
