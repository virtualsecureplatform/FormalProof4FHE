module
public import FormalProof4FHE.HasteBoots.WhirJointReader

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCheckedMachine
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


/-- Extraction for a specified prelude, with its own query budget,
history and cache disagreement term. -/
def Guarantee (left : Source br gl rl h t b f) (right : Source ks gr rr h t b f)
    : Prop :=
    let z := geometry pow18
    let pub0 := publicData ctx (registered (design (jobs stages)))
    let boot := WhirMultiplicity.prepare (registered (design (jobs stages)))
      (WhirLookupRegistration.before pr fuel attempts br ks mode)
    let r := install z (best z pr pub0 q fuel boot)
    let l := WhirNonceOffsets.initial pr (publicData ctx (registered (design (jobs stages))))
    let sc := schedule (readers k r) pr (publicData ctx (registered (design (jobs stages)))) l
      (@OracleProgramMachine.step (Option (WhirForkVerifier.Result k))) q
    let cfg := build pr l sc
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) +
        WhirGkrBooks.risk q (LiftWhirAndGkr.bjListSize b f) (LiftWhirAndGkr.bjListSize b f) +
        (cost q gl b + cost q gr b) + WhirFirstCache.cost q + (2 * WhirSeedPrefix.risk q 32 +
          WhirJointReader.joint z pr pub0 q fuel boot) ∧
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

variable (left : Source br gl rl h t b f) (right : Source ks gr rr h t b f)

theorem linked (link : Link pr fuel attempts mode (jobs stages))
    (hq : q ≤ 2^128) :
    Guarantee pow18 pr q fuel attempts mode stages ctx left right := by
  unfold Guarantee
  intro z pub boot r l sc cfg
  obtain ⟨exc,sz,ok⟩ := WhirReaderRisk.machine z pr q fuel attempts mode stages ctx left right link hq
  refine ⟨exc,sz.trans (add_le_add le_rfl ?_),ok⟩
  rw [two_mul]
  exact (WhirJointReader.bound z pr pub q fuel boot).trans
    (add_le_add (WhirSeedTiming.late_bound q 32 z pr pub boot fuel le_rfl) le_rfl)

/-- The original program keeps its query budget when the finite
certificate holds. No extra replay is included in its history. -/
theorem certified
    (cert : WhirPreludeCases.Certificate pr fuel attempts mode (jobs stages))
    (hq : q ≤ 2^128) :
    Guarantee pow18 pr q fuel attempts mode stages ctx left right :=
  WhirCheckedMachine.linked pow18 pr q fuel attempts mode stages ctx left right
    (fun w _ => (WhirPreludeCases.exact_link _ _ _ _ _).mp cert w trivial) hq

/-- The checked prelude needs no external alignment hypothesis.
Its query budget includes the two proof-side replays. -/
theorem machine (hq : q ≤ 2^128) :
    Guarantee pow18 pr q fuel attempts
      (WhirPreludeAudit.checked pr fuel attempts mode (jobs stages)) stages ctx left right :=
  WhirCheckedMachine.linked pow18 pr q fuel attempts _ stages ctx left right
    (WhirPreludeAudit.linked _ _ _ _ _) hq

end
end FormalProof4FHE.HasteBoots.WhirCheckedMachine
