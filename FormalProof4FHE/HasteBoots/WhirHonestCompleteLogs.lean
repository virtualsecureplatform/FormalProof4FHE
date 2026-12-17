module
public import FormalProof4FHE.HasteBoots.WhirHonestParentChecked

@[expose] public section
/-! Both sampled stages replay inside the charged lookup history. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteLogs
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestLoop (Run join pure_run)
open WhirHonestStageSampler (Plan generate replay exact_run passed)
open WhirStageReader (Spec Message pre)
open WhirRootRegistration (packets)
open WhirOtp (Memory)
open WhirLogSelection (Case)
open WhirAuxFork (Parent)
open WhirHonestParentChecked (receipts)
open WhirSharedMachine (shared)
noncomputable section

variable {p r : ℕ} (d : Digest) (f : ℕ) (w : World) (cfg : Spec p r)
  (msg : Message cfg) (log : List Observation)

structure Sample : Prop where
  emitted : ∃ a s, Run w (generate cfg d f a s) msg log
  gamma : cfg.gamma (pre cfg msg) = msg.out.gamma.2
  beta : (cfg.base (pre cfg msg)).beta = msg.out.beta.2

theorem replayed (ok : Sample d f w cfg msg log) :
    Run w (replay cfg d f msg) msg.out log ∧ log.length ≤ (r+4)*(f+3) := by
  obtain ⟨a,s,run⟩ := ok.emitted
  have le := WhirHonestStageRisk.stageCost d f (shared w) cfg a s
  unfold NativeBabyBearLookupLogBudget.Entries at le
  rw [run] at le
  exact ⟨((exact_run _ _ _ _ _).mp run).2,le⟩

theorem draws (ok : Sample d f w cfg msg log) (more : List Observation)
    (sub : log.Sublist more) : WhirStageAudit.Draws d f cfg msg w more := by
  obtain ⟨a,s,run⟩ := ok.emitted
  exact ⟨WhirPreludeTrace.extend (passed _ _ _ _ _ run) sub,ok.gamma,ok.beta⟩

variable (c : Case) (a : Parent) (x y : List Observation)

abbrev left := (packets c.reg a).left.payload
abbrev right := (packets c.reg a).right.payload

structure Pair : Prop where
  br : Sample c.d c.fuel w _ (left c a) x
  ks : Sample c.d c.fuel w _ (right c a) y

theorem both (ok : Pair w c a x y) :
    Run w (receipts c a) () (x ++ y) ∧
    (x ++ y).length ≤ (c.rl+c.rr+8)*(c.fuel+3) := by
  obtain ⟨l,hl⟩ := replayed _ _ _ _ _ _ ok.br
  obtain ⟨r,hr⟩ := replayed _ _ _ _ _ _ ok.ks
  constructor
  · unfold receipts
    rw [← List.append_nil y]
    exact join l (join r (pure_run _ _))
  · rw [List.length_append,show c.rl+c.rr+8 = (c.rl+4)+(c.rr+4) by omega,Nat.add_mul]
    exact Nat.add_le_add hl hr

theorem included (ok : Pair w c a x y) (xs ys : List Observation) :
    WhirStageAudit.Pair c.l c.z c.d c.fuel (packets c.reg) a w ((xs ++ (x ++ y)) ++ ys) := by
  have sub := (List.sublist_append_right xs (x ++ y)).trans (List.sublist_append_left _ ys)
  exact ⟨draws _ _ _ _ _ _ ok.br _ ((List.sublist_append_left _ _).trans sub),
    draws _ _ _ _ _ _ ok.ks _ ((List.sublist_append_right _ _).trans sub)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteLogs
