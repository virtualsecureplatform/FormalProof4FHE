module
public import FormalProof4FHE.HasteBoots.WhirPrefixCongruence

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMachineTransfer
open WhirGoldFour (K)
open WhirMultiProof (Cache)
open WhirActiveSchedule (Inputs readers)
open WhirHistorySchedule (schedule)
open WhirProofLoop (after)
open WhirProofRounds (key)
open WhirContinuation (Trace)
open WhirForkPath (Public)
open WhirAuxFork (Parent)
open WhirDecodedReader (Extension)
open scoped Classical
noncomputable section
open MeasureTheory
open WhirMerkleCache (cache)
open WhirDynamicSchedule (build)
open WhirSharedMachine (shared)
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


open WhirConcreteDomain (geometry)
open WhirReaderRisk (install best)
variable (pow18 : Bool) (pr : Digest) [NeZero k] (q fuel : ℕ)
variable {index : ℕ} (attempts : ℕ) (mode : Prelude br ks index k)
    (stages : Parent → WhirLiftTerminal.Stage br ks n m k) (ctx : Digest)


open WhirLocalMachine (enforce)
open WhirLookupRegistration (before)
open OracleProgram (run)
open WhirPrefixCongruence (done logs frozen cache_same)

variable (job : Parent → WhirTerminalMachine.Job br ks n m k)
  (pub : Public n m k) (tail : Parent → Wire k → Output k → Check Unit)

def original :=
  pipeline pr pub (prepare (registered (design job)) (before pr fuel attempts br ks mode)) fuel tail

def passes (w : World) :=
  (run (WhirPreludeAudit.guarded pr fuel attempts mode job) (shared w)).run.1.isSome = true

theorem same {w : World} (ok : passes pr fuel attempts mode job w) :
    (run (original pr fuel attempts (enforce pr fuel attempts mode job) job pub tail) (shared w)).run =
    (run (original pr fuel attempts mode job pub tail) (shared w)).run := by
  have eq := WhirLocalMachine.execution pr fuel attempts mode job w
  unfold passes at ok
  simp only [ok,ite_true,Prod.mk.eta] at eq
  simp only [original,pipeline,prepare,WhirForkExecution.next,OracleProgram.run_bind,
    ObservationReplay.run_bind,eq]

/-- Only accepted runs that fail the transcript check contribute. -/
def loss : Set World :=
  {w | (∃ x, (history OracleProgramMachine.step q
      (original pr fuel attempts mode job pub tail) w).1 = .inr (some x)) ∧
    ¬ passes pr fuel attempts mode job w}

theorem no_loss (cert : WhirPreludeCases.Certificate pr fuel attempts mode job) :
    loss pr q fuel attempts mode job pub tail = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro w ⟨⟨x,hx⟩,bad⟩
  have hit := WhirForkVerifier.completed q _ w x hx
  unfold original pipeline at hit
  obtain ⟨_,boot,_⟩ := split hit
  unfold prepare at boot
  obtain ⟨a,pre,_⟩ := split boot
  have raw := (WhirLookupRegistration.released pr fuel attempts br ks mode pre).2
  have link := (WhirPreludeCases.exact_link _ _ _ _ _).mp cert
  exact bad (Option.isSome_iff_exists.mpr ⟨a,
    (WhirPreludeAudit.link_iff _ _ _ _ _).mp link w a raw.1⟩)

/-- Extraction for the unchanged pipeline. The auxiliary reader and its
disagreement bound use the checked trace distribution. -/
theorem machine (hq : q ≤ 2^128) (left : Source br gl rl h t b f) (right : Source ks gr rr h t b f) :
    let z := geometry pow18
    let pub0 := publicData ctx (registered (design (jobs stages)))
    let boot := WhirMultiplicity.prepare (registered (design (jobs stages)))
      (WhirLookupRegistration.before pr fuel attempts br ks (enforce pr fuel attempts mode (jobs stages)))
    let r := install z (best z pr pub0 q fuel boot)
    let l := WhirNonceOffsets.initial pr (publicData ctx (registered (design (jobs stages))))
    let sc := schedule (readers k r) pr (publicData ctx (registered (design (jobs stages)))) l
      (@OracleProgramMachine.step (Option (WhirForkVerifier.Result k))) q
    let cfg := build pr l sc
    let pub := publicData ctx (registered (design (jobs stages)))
    let after := fun a p (o : WhirForkVerifier.Output k) =>
      let data := stage pub a p o.batch o.lin o.fold
      WhirContinuation.check (WhirFinalPath.Setup.build q cfg) fuel (inst pub a p data o.beta)
        data o.beta o.eta o.post p.proof o.table
    let prog := original pr fuel attempts mode (jobs stages) pub after
    let machineStep := @OracleProgramMachine.step (Option (WhirForkVerifier.Result k))
    let report := fun (w : World) (a : Parent) (p : Wire k) (o : Output k)
        (prog : Check (WhirForkVerifier.Result k)) =>
        let old := oldAt machineStep prog q pr etaTag o.preEta w
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        let c := circuit (registered (design (jobs stages)) a)
        let aux := WhirFinalPath.Setup.build q cfg
        let P := pack i old d o.beta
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
            (stages a).right (e.base 0) (e.base 2)
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) +
        WhirGkrBooks.risk q (LiftWhirAndGkr.bjListSize b f) (LiftWhirAndGkr.bjListSize b f) +
        (cost q gl b + cost q gr b) + WhirFirstCache.cost q + (2 * WhirSeedPrefix.risk q 32 +
          WhirJointReader.joint z pr pub0 q fuel boot) +
        law (loss pr q fuel attempts mode (jobs stages) pub after) ∧
      ∀ w ∉ exc, ∀ (a : WhirAuxFork.Parent) (p : Wire k) (o : WhirForkVerifier.Output k),
        (history machineStep q prog w).1 = .inr (some (a,p,o)) →
          report w a p o prog := by
  intro z pub0 boot r l sc cfg pub after prog machineStep report
  obtain ⟨exc,size,good⟩ := WhirLocalMachine.machine pr fuel attempts mode pow18 q stages ctx left right hq
  let bad := loss pr q fuel attempts mode (jobs stages) pub after
  refine ⟨exc ∪ bad,(measure_union_le _ _).trans (add_le_add size le_rfl),?_⟩
  intro w outside a p o completed
  have ok : passes pr fuel attempts mode (jobs stages) w :=
    by_contra fun fail => outside (.inr ⟨⟨_,completed⟩,fail⟩)
  let checked := original pr fuel attempts (enforce pr fuel attempts mode (jobs stages))
    (jobs stages) pub after
  have eq : (run checked (shared w)).run = (run prog (shared w)).run :=
    same pr fuel attempts mode (jobs stages) pub after ok
  have hit : (history machineStep q checked w).1 = .inr (some (a,p,o)) := by
    rw [done,eq]
    exact (done q _).mp completed
  have got : report w a p o checked := good w (fun hx => outside (.inl hx)) a p o hit
  have he : (run checked (shared w)).run.2 = (run prog (shared w)).run.2 := congrArg Prod.snd eq
  dsimp only [report,machineStep] at got ⊢
  unfold oldAt at got
  rw [frozen q he] at got
  simp only [WhirLiftFreeze.Result,WhirGkrBooks.Located,
    WhirDeltaParent.Observed,logs q he,cache_same q he] at got ⊢
  exact got

end
end FormalProof4FHE.HasteBoots.WhirMachineTransfer
