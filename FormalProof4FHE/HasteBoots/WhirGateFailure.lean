module
public import FormalProof4FHE.HasteBoots.WhirHonestGate

@[expose] public section
/-! Classify failure on the actual shared oracle path. A finished
extension request cannot fail the profile check. -/
namespace FormalProof4FHE.HasteBoots.WhirGateFailure
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open WhirSharedMachine (shared)
open WhirGroundQueries (answer)
open WhirForkExecution (Check next scalar)
open WhirHonestLoop (Frames rest draw)
open WhirGateTransfer (rTag zTag)
open WhirGateReplay (rhoTag)
open WhirHonestGate (generate frames initial)
open WhirGateWire (yFrame)
open WhirGoldFour (K)
open WhirGateLayout (Circuit)
open WhirOtp (Memory)
noncomputable section

variable {A B : Type} (pr : Digest) (fuel : ℕ) (w : World)

theorem profile (tag pre : Input) (st : NativeFieldVector.State) (tr : Transcript)
    (done : (WhirRowSearch.draw pr tag pre fuel (shared w)).1 = .finished st tr) :
    tr.profile = pr := by
  let parent := NativeExtensionRequest.prepare (TypedFieldRequest.prepare ⟨pre,pr⟩ .scalar) 4 7
  have result := NativeFieldVector.request_finished_parent goldilocksModulus fuel parent tag 4
    (shared w) st tr done
  have eq := congrArg NativeFieldVector.stateOf done
  unfold WhirRowSearch.draw TypedFieldRequest.extension NativeExtensionRequest.request at eq
  simp only [one_mul,NativeFieldVector.run_request,NativeFieldVector.driveExecute,
    NativeFieldVector.finish_state] at eq
  have header := NativeFieldVector.header_preserved goldilocksModulus fuel
    (NativeFieldVector.initial (WhirRowSearch.source pr tag pre) 4) (shared w)
  change (NativeFieldVector.execute goldilocksModulus fuel
    (NativeFieldVector.initial (WhirRowSearch.source pr tag pre) 4) (shared w)).1 = st at eq
  rw [eq] at header
  rw [result]
  change st.phase.pending.profile = pr
  rw [header.1]
  rfl

def Exhausted (tag pre : Input) :=
  ∃ st, (WhirRowSearch.draw pr tag pre fuel (shared w)).1 = .suspended st

theorem exhausted (tag pre : Input) :
    answer (scalar pr fuel tag pre) w = none ↔ Exhausted pr fuel w tag pre := by
  unfold answer scalar Exhausted
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  generalize eq : (WhirRowSearch.draw pr tag pre fuel (shared w)).1 = status
  cases status with
  | suspended st =>
    constructor
    · exact fun _ => ⟨st,rfl⟩
    · intro _
      unfold WhirRowSearch.draw at eq
      simp only [eq]
      rfl
  | finished st tr =>
    have ok := profile pr fuel w tag pre st tr eq
    unfold WhirRowSearch.draw at eq
    simp [eq,WhirForkExecution.guard,ok,OracleProgram.run]

theorem failed_next (p : Check A) (f : A → Check B) :
    answer (next p f) w = none ↔ answer p w = none ∨
      ∃ x, answer p w = some x ∧ answer (f x) w = none := by
  unfold answer next
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  cases (OracleProgram.run p (shared w)).run.1 <;>
    simp [OracleProgram.run]
  rfl

def Stalled (tag : Input) : (n : ℕ) → Frames n → Input → Prop
  | 0, _, _ => False
  | n+1, f, pre =>
    let input := pre ++ (f 0 0).extra
    Exhausted pr fuel w tag input ∨
      ∃ x, answer (scalar pr fuel tag input) w = some x ∧ Stalled tag n (rest f x.2) x.1

theorem stalled (tag : Input) (n : ℕ) (f : Frames n) (pre : Input) :
    answer (draw pr fuel tag n f pre) w = none ↔ Stalled pr fuel w tag n f pre := by
  induction n generalizing pre with
  | zero => simp [draw,Stalled,answer,OracleProgram.run]
  | succ n ih =>
    rw [draw,Stalled,failed_next]
    simp only [failed_next,exhausted,ih]
    simp [answer,OracleProgram.run]

theorem reason {n m k : ℕ} (c : Circuit n m k) (a : Memory) (lin : K) (pre : Input) :
    let start := pre ++ yFrame (initial c a lin)
    answer (generate pr fuel c a lin pre) w = none ↔
      Stalled pr fuel w rTag k WhirHonestGate.empty start ∨
      ∃ r, answer (draw pr fuel rTag k WhirHonestGate.empty start) w = some r ∧
        (Exhausted pr fuel w rhoTag r.post ∨
         ∃ s, answer (scalar pr fuel rhoTag r.post) w = some s ∧
           (s.2 = 0 ∨ Stalled pr fuel w zTag k (frames c a lin r.xs s.2) s.1)) := by
  dsimp only
  rw [generate,failed_next,stalled]
  apply or_congr Iff.rfl
  apply exists_congr
  intro r
  rw [failed_next,exhausted]
  apply and_congr Iff.rfl
  apply or_congr Iff.rfl
  apply exists_congr
  intro s
  apply and_congr Iff.rfl
  by_cases h : s.2 = 0
  · rw [WhirForkExecution.guard,ite_eq_right (not_not.mpr h)]
    exact iff_of_true rfl (.inl h)
  · rw [WhirForkExecution.guard,ite_eq_left h,failed_next,stalled]
    simp [h,answer,OracleProgram.run]

end
end FormalProof4FHE.HasteBoots.WhirGateFailure
