module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceExceptionCost

@[expose] public section
/-! Screen both ordinary query lists before reconstructing the openings. A flagged row needs no circuit arithmetic. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateDesign (Setup)
open InputIndexedOracle (World law)
open HayateAverage (mean)
open HayateWave (mass cut)
open MeasureTheory
open HayateRustCalls (Value)
open TranscriptFrame (lengthLimit)
open ByteOracle.Xof (Long Output risk oracle)
open ByteOracle.Xof.Deferred.Packed (Suite wrong)
open ByteOracle.Xof.Deferred.Packed.Adaptive
open scoped Classical
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

variable {L n k : ℕ} {α S D E R : Type} {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k}
    {cfg : Suite l r} {key : Setup → HayateStatementWords.Key} {obj : Setup → Bool → Value α}
    {program : Setup → Output L R → Drivers L α D E}
open ByteOracle.Xof.Deferred.Packed
open Submission (full full_limit)
open ByteOracle.Xof (Event table)
open Inventory (Labels derive load)
open Wire.Replay.Single.Xof (hash)
open Filter
variable {event : Event full R} {a : Setup} {w : World} {pk : HayateStatementWords.Key}

open Wire (Bytes)
open ByteOracle (Outer on_outer)
open ByteOracle renaming outer → outerKey
open ByteOracle.Xof (response)
open HayateCallList (effective)
open HayateFramed (adjacent)
open HayateProfiles renaming Tape → DrawTape
open HayateQuantumFold (scalar)
open HayateRustAccess (page)
open HayateWide (Reads)
variable {xs ys : List Bytes} {x y : Bytes} {log : CallLog α}


namespace CallLog

def decideAudit (cfg : Suite l r) (obj : Setup → Bool → Value α) (a : Setup)
    (pre : List Bytes) (log : CallLog α) (rows : List Audit.Row) :
    Program full (Option (Report full l r)) :=
  if h : ∃ i, Audit.Flag rows i then Program.done (some (Audit.stoppedReport l r h.choose))
  else audit cfg obj a pre log

def screen (cfg : Suite l r) (obj : Setup → Bool → Value α) (a : Setup)
    (pre : List Bytes) (log : CallLog α) : Program full (Option (Report full l r)) :=
  (Audit.read log.checkedDraws).bind (decideAudit cfg obj a pre log)

def Reviewed (log : CallLog α) (cfg : Suite l r) (obj : Setup → Bool → Value α)
    (ctx : Contexts) (a : Setup) (pk : HayateStatementWords.Key) (w : World) :=
  ∃ report n, (screen cfg obj a (prefixQueries ctx a pk w) log).Gives w (some report) n ∧
    After.exposed cfg pk a (table full w) report ∧ 7 + 2113565 + log.charge + n ≤ 2^40

theorem scan_le (log : CallLog α) : log.checkedDraws.length ≤ log.charge := by
  have size (ls : List (ArgumentsAt α × List Bytes)) :
      (ls.flatMap fun leg => Audit.indices leg.2).length ≤
        (ls.map fun leg => leg.2.length).sum := by
    induction ls with
    | nil => exact le_rfl
    | cons leg ls ih =>
      rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (Audit.length.trans (List.length_filter_le _ _)) ih
  exact (size log.openings).trans (by unfold charge; omega)

variable {ctx : Contexts} {call : Pair cfg a w} {bs cs : Bytes} {claim : Circuit.Statement k}
    {stream : HayatePayload.Stream} {p : Game.ReaderPair α}

theorem flagged (bound : log.within) (bad : ¬ Audit.Clear w log.checkedDraws) :
    log.Reviewed cfg obj ctx a pk w := by
  have h := not_not.mp bad
  have ok : (decideAudit cfg obj a (prefixQueries ctx a pk w) log
      (Audit.entries w log.checkedDraws)).Gives w
        (some (Audit.stoppedReport l r h.choose)) 0 := by
    rw [decideAudit,dite_eq_left h]
    exact Program.pure _
  refine ⟨_,_,(Audit.read_ok w log.checkedDraws).bind ok,h.choose_spec.exposed _ _ _,?_⟩
  unfold within at bound
  have := log.scan_le
  omega

theorem Indexed.reviewed (idx : log.Indexed obj call bs cs)
    (ok : call.Checked pk (shown full call []) claim stream bs cs)
    (ran : (p.submit cfg obj a).Ran call bs cs)
    (failure : wrong claim) (bound : log.within)
    (safe : Audit.Clear w log.checkedDraws) :
    log.Reviewed cfg obj p.ctx a pk w := by
  have eq : prefixQueries p.ctx a pk w = call.prepare (pk := pk) := by
    change PublicRows.build a _ pk (p.submit cfg obj a).leftCtx (p.submit cfg obj a).rightCtx = _
    rw [ran.primary,ran.secondary]
    rfl
  have pass : (decideAudit cfg obj a (prefixQueries p.ctx a pk w) log
      (Audit.entries w log.checkedDraws)).Gives w
        (some (Submission.actual full pk call)) (reviewCost call pk) := by
    rw [decideAudit,dite_eq_right safe,eq]
    exact idx.replay ok ran
  have total := idx.total bound ok
  have cap : Submission.allowed call pk := by
    unfold Submission.allowed
    have := idx.cost (pk := pk)
    omega
  exact ⟨_,_,(Audit.read_ok w log.checkedDraws).bind pass,
    After.expose cfg full_limit (ran.exposed ok full_limit cap failure),total⟩

end CallLog

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
