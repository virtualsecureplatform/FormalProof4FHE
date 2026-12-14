module
public import FormalProof4FHE.HasteBoots.WhirScalarEvidence

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirActiveSchedule
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirMultiProof (Cache targets)
open WhirDigestReads (On)
open WhirProofRounds (key commit)
open WhirProofLoop (Stage Output after Proof)
open WhirGoldFour (K)
open WhirForkPath (Public)
open WhirHistorySchedule (schedule)
open WhirContinuation (Trace endInput)
open WhirMerkleCache (cache)
open WhirSharedMachine (history)
open WhirAttemptReceipt (Available Current)
open WhirScalarEvidence (Evidence visible)
open WhirTicketReplay (point)
open WhirTotalView (view bad)
noncomputable section

variable {S R : Type} {g k n m : ℕ}

/-- Cache selection uses transcript bytes alone. The four lookups can differ. -/
structure Inputs (g : ℕ) where
  w : K
  half : w^(2^16) = -1
  grind : g = 17 ∨ g = 18
  initial : Input → Cache
  first : Input → Cache
  second : Input → Cache
  third : Input → Cache

def readers (k : ℕ) (a : Inputs g) : WhirHistorySchedule.Inputs g k :=
  ⟨a.w,a.half,a.grind,fun xs _ => a.initial xs,fun xs _ => a.first xs,
    fun xs _ => a.second xs,fun xs _ => a.third xs⟩

variable (a : Inputs g) [NeZero k] (pr : Digest) (pub : Public n m k)
    (step : S → OracleMachine.Command S R) (q : ℕ)
    (pre : Input) (p : Proof) (start : S) (u : World)

def eta : Fin 1 → WhirPriorScalars.Request :=
  fun _ => ⟨WhirSharedSumcheck.etaTag,WhirInitialReplay.offset pr pub⟩

theorem initialWord {w : World} (eq : view pr pre (eta pr pub) w = view pr pre (eta pr pub) u) :
    let b := WhirFirstReader.block pr pub (readers k a).initial
    (b.init pre (view pr pre b.prior w)).1 = (b.init pre (view pr pre b.prior u)).1 := by
  have h : view pr pre (WhirInitialReplay.requests pr pub) w 0 =
      view pr pre (WhirInitialReplay.requests pr pub) u 0 := congrFun eq 0
  simp only [WhirFirstReader.block,WhirFirstReader.atEta,readers,h]

def Live {j : ℕ} (round t : ℕ) (stage : Stage j) (out : Output j) (xs : Input)
    (extra : List Observation → Prop) :=
  let seed := out.reply.queries.seed
  let x := key round stage.msg (after xs out)
  Available step start q t seed stage.msg.nonce u ∧
    ∀ i, Current step start q t seed stage.msg.nonce u i →
      let log := (history step i start u).2
      Evidence pr x (WhirAlphaPlan.plan pr round j 0 xs.length) log u ∧
      Evidence pr seed.2.input (point x.length) log u ∧ extra log

def Steps (tr : Trace) :=
  let x := tr.first
  let y := tr.second
  let z := tr.third
  let frozen := cache step start q u
  let endTr := endInput pr z tr.last
  let seed := (WhirJointQueries.seedPhase (commit p.final endTr) u).run.1
  WhirDecodedReader.Extension pub.ctx 1 frozen (a.first (key 0 p.initial.msg (after pre x)))
    p.initial.msg.nextRoot 13 3 ∧
  Available step start q 106 x.reply.queries.seed p.initial.msg.nonce u ∧
  WhirDecodedReader.Extension pub.ctx 2 frozen (a.second (key 1 p.second.msg (after x.reply.post y)))
    p.second.msg.nextRoot 12 3 ∧
  Available step start q 78 y.reply.queries.seed p.second.msg.nonce u ∧
  WhirDecodedReader.Extension pub.ctx 3 frozen (a.third (key 2 p.third.msg (after y.reply.post z)))
    p.third.msg.nextRoot 13 1 ∧
  Available step start q 47 z.reply.queries.seed p.third.msg.nonce u ∧
  Available step start q 34 seed p.final.nonce u

theorem recover (l : ℕ) (good : u ∉ bad) {tr : Trace}
    (seen : Steps a pr pub step q pre p start u tr) :
    WhirHistorySchedule.Steps (readers k a) pr pub l step q pre p start u tr := by
  obtain ⟨x,ax,y,ay,z,az,last⟩ := seen
  exact ⟨x,WhirTicketReplay.sufficient _ _ _ _ _ _ _ _ _ _ good ax,
    y,WhirTicketReplay.sufficient _ _ _ _ _ _ _ _ _ _ good ay,
    z,WhirTicketReplay.sufficient _ _ _ _ _ _ _ _ _ _ good az,
    WhirTicketReplay.sufficient_last _ _ _ _ _ _ good last⟩

end
noncomputable section
open MeasureTheory
open WhirTotalView (view)
open WhirMerkleCache (cache)
open WhirInitialReplay (prior)
open WhirDigestReads (On)
open WhirFirstReader (required)
open WhirDynamicSchedule (build)
open WhirSharedMachine (shared)
open WhirTotalView (bad)
open WhirLiftFreeze (Source cost Result)
open WhirLookupRegistration (Setup)
variable {br ks : Setup} {n m k gl gr rl rr h t b f : ℕ}
open WhirLiftTerminal (Stage jobs Sound)

open InputIndexedOracle NativeTranscript
open WhirTerminalMachine (Link design Seen)
open WhirGkrLink (Checked)
open WhirGkrCircuit (registered Verified)
open WhirGkrTerminal (Valid)
open WhirLookupRegistration (Prelude)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirForkExecution (Check split)
open WhirMultiplicity (prepare publicData circuit)
open WhirForkVerifier (Machine Wire Output pipeline stage inst)
open WhirGateLayout (terminal)
open WhirGateCubic (Correct)
open WhirGateLoop (result)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (pack)
open WhirCacheAgreement (oldAt)
open WhirEtaBase (Extraction cross)
open WhirDeltaGroups (Separated)

variable {index g : ℕ} (pr : Digest) (fuel attempts : ℕ) (mode : Prelude br ks index k)
    (stages : WhirAuxFork.Parent → WhirLiftTerminal.Stage br ks n m k)
variable (ctx : Digest)
variable [NeZero k] (q : ℕ)
theorem machine (left : Source br gl rl h t b f) (right : Source ks gr rr h t b f)
    (link : Link pr fuel attempts mode (jobs stages))
    (r : Inputs g) (hq : q ≤ 2^128) :
    let l := WhirNonceOffsets.initial pr (publicData ctx (registered (design (jobs stages))))
    let sc := schedule (readers k r) pr (publicData ctx (registered (design (jobs stages)))) l
      (@OracleProgramMachine.step (Option (WhirForkVerifier.Result k))) q
    let cfg := build pr l sc
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) +
        WhirGkrBooks.risk q (LiftWhirAndGkr.bjListSize b f) (LiftWhirAndGkr.bjListSize b f) +
        (cost q gl b + cost q gr b) + WhirFirstCache.cost q ∧
      ∀ w ∉ exc, ∀ (a : WhirAuxFork.Parent) (p : Wire k) (o : WhirForkVerifier.Output k),
        let pub := publicData ctx (registered (design (jobs stages)))
        let after := fun a p (o : WhirForkVerifier.Output k) =>
          let data := stage pub a p o.batch o.lin o.fold
          WhirContinuation.check (WhirFinalPath.Setup.build q cfg) fuel (inst pub a p data o.beta)
            data o.beta o.eta o.post p.proof o.table
        let prog := pipeline pr pub (WhirMultiplicity.prepare (registered (design (jobs stages))) (WhirLookupRegistration.before pr fuel attempts br ks mode)) fuel after
        let machineStep := @OracleProgramMachine.step (Option (WhirForkVerifier.Result k))
        (history machineStep q prog w).1 = .inr (some (a,p,o)) →
        let old := oldAt machineStep prog q pr etaTag o.preEta w
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        let c := circuit (registered (design (jobs stages)) a)
        let aux := WhirFinalPath.Setup.build q cfg
        let P := pack i old d o.beta
        (WhirDecodedReader.Base pr o.preEta a i old (cache machineStep prog q w) o.eta →
          WhirDecodedReader.Base pr o.preEta a i old
            (r.initial o.preEta) o.eta) →
        (∀ tr, (OracleProgram.run (WhirContinuation.program aux fuel i d o.beta o.eta o.post
          p.proof o.table) (shared w)).run.1 = some tr →
          Steps r pr pub machineStep q o.post p.proof prog w tr) →
        Seen pr fuel w (history machineStep q prog w).2 (jobs stages a) ∧
        Checked pr fuel attempts w (history machineStep q prog w).2 (design (jobs stages) a).left ∧
        Checked pr fuel attempts w (history machineStep q prog w).2 (design (jobs stages) a).right ∧
        (∀ j, WhirMultiProof.metadata i.commitments.ctx old (i.commitments.roots j) = p.groups j) ∧
        ∃ e : Extraction (P.frame aux.first.toConfig),
          (cross e P.weights P.sent).actual = P.sent ∧
          ((terminal c (result o.batch)).bind (e.base 0) (e.base 3)).Consistent ∧
          (∀ j, (c.equations j).value (e.base 0) (e.base 3) = 0) ∧
          Correct c (e.base 0) (e.base 3) ∧
          Separated (registered (design (jobs stages)) a).br 1 (e.base 0) (e.base 1) ∧
          Separated (registered (design (jobs stages)) a).ks 2 (e.base 0) (e.base 2) ∧
          Verified (design (jobs stages) a) (e.base 0) (e.base 1) (e.base 2) ∧
          Valid (design (jobs stages) a).left (jobs stages a).layout.left.data (e.base 0) ∧
          Valid (design (jobs stages) a).right (jobs stages a).layout.right.data (e.base 0) ∧
          Sound (stages a) (e.base 0) ∧
          Result left pr machineStep prog q index w i.commitments _ _
            (stages a).left (e.base 0) (e.base 1) ∧
          Result right pr machineStep prog q index w i.commitments _ _
            (stages a).right (e.base 0) (e.base 2) := by
  obtain ⟨exc,sz,h⟩ := WhirHistorySchedule.machine pr fuel attempts mode stages ctx q
    left right link (readers k r) hq
  refine ⟨exc ∪ bad,(measure_union_le _ _).trans ?_,?_⟩
  · rwa [WhirTotalView.null,add_zero]
  intro w out a p o pub after prog machineStep done old d i c aux P seen tracked
  obtain ⟨ne,good⟩ := not_or.mp out
  apply h w ne a p o done seen
  intro tr ok
  exact recover r pr pub machineStep q o.post p.proof prog w
    (WhirNonceOffsets.initial pr pub) good (tracked tr ok)

end
end FormalProof4FHE.HasteBoots.WhirActiveSchedule
