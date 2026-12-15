module
public import FormalProof4FHE.HasteBoots.WhirHonestDraw

@[expose] public section
/-! Characterize rejection before opening a round, following only the
scalar inputs reached by the verifier. -/
namespace FormalProof4FHE.HasteBoots.WhirRoundFailure
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedSumcheck (State alphaTag boolean horner)
open WhirPublicRounds (Poly values frame)
open WhirProofLoop (execute post Stage Output)
open WhirForkExecution (scalar)
open WhirGroundQueries (answer)
open WhirGateFailure (Exhausted exhausted failed_next)
open WhirHonestRound (Prefix)
open WhirOodBinding (Edge)
open WhirProofRounds (exchange)
noncomputable section

variable (w : World) (pr : Digest) (round fuel : ℕ)

def Rejected : (h : ℕ) → (Fin h → Poly) → ℕ → Input → K → Prop
  | 0, _, _, _, _ => False
  | h+1, msg, j, pre, sigma =>
    let input := pre ++ frame round j (msg 0)
    boolean (values (msg 0)) ≠ sigma ∨ Exhausted pr fuel w alphaTag input ∨
    ∃ x, answer (scalar pr fuel alphaTag input) w = some x ∧
      Rejected h (Fin.tail msg) (j+1) x.1 (horner (values (msg 0)) x.2)

theorem rejected (h : ℕ) (msg : Fin h → Poly) (j : ℕ) (pre : Input) (sigma : K) :
    answer (execute pr round fuel h msg j pre sigma) w = none ↔
      Rejected w pr round fuel h msg j pre sigma := by
  induction h generalizing j pre sigma with
  | zero => simp [execute,Rejected,answer,OracleProgram.run]
  | succ h ih =>
    rw [execute,Rejected,WhirProofProgram.ensure]
    split
    next eq =>
      simp only [failed_next,exhausted,ih]
      simp [eq,answer,OracleProgram.run]
    next bad =>
      simp [bad,answer,OracleProgram.run]
      rfl

variable {S R : Type} {b k d t g : ℕ} (q : ℕ) (edge : Edge S R q b k d t g)
    (s : State K) (pre : Input) (stage : Stage k)

def Failure :=
  Rejected w edge.profile round fuel k stage.checks 0 pre s.sigma ∨
  ∃ recs, answer (execute edge.profile round fuel k stage.checks 0 pre s.sigma) w = some recs ∧
    WhirHonestDraw.Failure w g b t edge.profile round fuel stage.msg (post k recs pre)

theorem ready :
    (∃ o, Prefix w round fuel q edge s pre stage o) ↔
      ¬ Failure w round fuel q edge s pre stage := by
  unfold Failure
  simp only [← rejected,← WhirHonestDraw.failed]
  constructor
  · rintro ⟨o,he,hx⟩ (bad|⟨recs,h,bad⟩)
    · rw [he] at bad
      contradiction
    · have eq := Option.some.inj (h.symm.trans he)
      subst recs
      rw [show post k o.trace pre = WhirProofLoop.after pre o from rfl,hx] at bad
      contradiction
  · intro good
    cases he : answer (execute edge.profile round fuel k stage.checks 0 pre s.sigma) w with
    | none => exact (good (.inl he)).elim
    | some recs =>
      cases hx : answer (exchange edge.profile round fuel b t g stage.msg (post k recs pre)) w with
      | none => exact (good (.inr ⟨recs,he,hx⟩)).elim
      | some rep => exact ⟨⟨recs,rep⟩,he,hx⟩

open WhirProofLoop (roundProgram)
open WhirHonestPrepare (success)
open WhirMultiProof (Quartic ext)
open WhirProofRounds (authenticate)

theorem necessary (op : List ℕ → WhirForkExecution.Check Unit) (o : Output k)
    (h : answer (roundProgram round fuel q edge s pre stage op) w = some o) :
    ¬ Failure w round fuel q edge s pre stage := by
  rw [roundProgram,success] at h
  obtain ⟨recs,he,h⟩ := h
  rw [success] at h
  obtain ⟨rep,hx,_⟩ := h
  exact (ready ..).mp ⟨⟨recs,rep⟩,he,hx⟩

theorem extension (ctx : Digest) (data : ℕ → Fin (2^k) → Quartic)
    (size : b ≤ 32) (pos : 0 < t) :
    (∃ o : Output k, answer (roundProgram round fuel q edge s pre stage fun js =>
      authenticate ctx (WhirHonestTree.root w (fun i => ext ctx round i) data b)
        round b js (WhirHonestQueries.opening w ctx round b data o.reply.queries.unique)) w =
      some o) ↔ ¬ Failure w round fuel q edge s pre stage := by
  constructor
  · rintro ⟨o,h⟩
    exact necessary w round fuel q edge s pre stage _ o h
  · intro ok
    obtain ⟨o,h⟩ := (ready ..).mpr ok
    exact ⟨o,WhirHonestRound.extension w round fuel q edge s pre stage o ctx data size pos h⟩

open WhirGroupSlots (Info Table Blocks Accepted)
open WhirOpeningRows (Flat)
open WhirHonestBase (opening maskRoot Committed)
open WhirProofProgram (prepare base)

theorem first (e : Edge S R q 15 k d t g) (info : Info) (ctx : Digest)
    (tab : Table) (rows : Blocks) (mask : Flat) (groups : Accepted info tab)
    (bound : Committed w ctx tab rows info) (pos : 0 < t) :
    (∃ o : Output k,
      let c := WhirHonestRound.commitments w ctx info
      let op := opening w c.ctx tab rows mask o.reply.queries.unique
      answer (prepare info c op.paths.length) w = some tab ∧
      answer (roundProgram 0 fuel q e s pre stage fun js =>
        base info c (maskRoot w c.ctx mask) tab js op) w = some o) ↔
      ¬ Failure w 0 fuel q e s pre stage := by
  constructor
  · rintro ⟨o,_,h⟩
    exact necessary w 0 fuel q e s pre stage _ o h
  · intro ok
    obtain ⟨o,h⟩ := (ready ..).mpr ok
    exact ⟨o,WhirHonestRound.first w fuel q s pre stage o e info ctx tab rows mask groups bound pos h⟩

end
end FormalProof4FHE.HasteBoots.WhirRoundFailure
