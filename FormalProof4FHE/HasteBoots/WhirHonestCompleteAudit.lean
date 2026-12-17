module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveReceipts

@[expose] public section
/-! Release all three lookup audits from a single recorded execution. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteAudit
open InputIndexedOracle NativeTranscript ObservationReplay
open NativeRootMessage (Digest)
open WhirSharedMachine (shared)
open WhirForkExecution (Passed Check)
open WhirLookupRegistration (Setup Prelude before rawBefore)
open WhirHonestLoop (Run)
open WhirStageReader (Spec Package)
open WhirAuxFork (Parent)
open WhirMultiplicity (Body)
open WhirPreludeAudit (guarded Returns)
open WhirPreludeCases (tape)
open WhirStageAudit (replay)
open WhirMuAnchor (Anchor)
noncomputable section

variable {w : World} {log : List Observation} {pr : Digest} {fuel : ℕ}

theorem stage {p r : ℕ} {l : Spec p r} {x : WhirStageReader.Message l}
    (agree : Agrees (shared w) log) (ok : WhirStageAudit.Draws pr fuel l x w log) :
    WhirStageAudit.Draws pr fuel l x (tape log) log :=
  ⟨(replay agree).mpr ok.1,ok.2⟩

theorem anchor {mu : WhirGoldFour.K} {head : Input}
    (agree : Agrees (shared w) log) (ok : Anchor pr fuel w log mu head) :
    Anchor pr fuel (tape log) log mu head := by
  obtain ⟨x,y,h,seen⟩ := ok
  exact ⟨x,y,h,(replay agree).mpr seen⟩

private theorem replayed {A : Type} {p : Check A} {a : A} (h : Run w p a log) :
    Agrees (shared w) log ∧ (OracleProgram.run p (shared (tape log))).run.1 = some a := by
  have agree := (OracleProgram.run_replay p).truthful (shared w)
  rw [h] at agree
  have hit : Passed w log p a := by rw [Passed,h]; exact ⟨rfl,List.Sublist.refl _⟩
  exact ⟨agree,((replay agree).mpr hit).1⟩

variable {br ks : Setup} {pl pk rl rr n m k index : ℕ}
    (l : Spec pl rl) (z : Spec pk rr) (d : Digest) (f t : ℕ)
    (mode : Prelude br ks index k) (packets : Parent → Package l z br ks n m k)
    (job : Parent → WhirTerminalMachine.Job br ks n m k)

abbrev first := WhirMuGate.audit l z d f t mode packets
abbrev second := WhirStageAudit.audit l z d f t (first l z d f t mode packets) packets

theorem release {a : Parent} {b : Body k}
    (plain : mode.gate = none)
    (raw : Run w (rawBefore d f t br ks mode) (a,b) log)
    (links : Returns w (guarded d f t mode job) (a,b))
    (stages : WhirStageAudit.Pair l z d f packets a w log)
    (starts : WhirMuGate.Pair l z d f packets a w log) :
    Run w (before d f t br ks (WhirLocalMachine.enforce d f t
      (second l z d f t mode packets) job)) (a,b) log := by
  obtain ⟨agree,eq⟩ := replayed raw
  have mu : WhirMuGate.test l z d f t mode packets log := by
    intro x y hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hit.symm.trans eq))
    exact ⟨anchor agree starts.1,anchor agree starts.2⟩
  have draw : WhirStageAudit.test l z d f t (first l z d f t mode packets) packets log := by
    intro x y hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hit.symm.trans eq))
    exact ⟨stage agree stages.1,stage agree stages.2⟩
  have links' : Returns w (guarded d f t (second l z d f t mode packets) job) (a,b) := links
  have start : Run w (before d f t br ks mode) (a,b) log := by rw [before,plain]; exact raw
  unfold Returns at links'
  unfold Run at start ⊢
  rw [WhirLocalMachine.execution,links']
  simp only [Option.isSome_some,ite_true,Prod.mk.eta]
  rw [WhirStageAudit.execution,WhirMuGate.execution,start]
  simp only [ite_eq_left mu,ite_eq_left draw]

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteAudit
