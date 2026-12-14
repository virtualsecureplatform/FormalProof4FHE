module
public import FormalProof4FHE.HasteBoots.WhirFirstReader
public import FormalProof4FHE.HasteBoots.WhirFirstCache

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirFirstMachine
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirGatePlan (count)
open WhirFoldTransfer (Attempt)
open WhirJointQueries (Log)
open WhirDynamicPlan (Phase)
open WhirCarrySchedule (Control Choices Exposure)
open WhirFirstReader (Reader)
open WhirProofLoop (challenges)
open WhirTotalView (view)
noncomputable section

abbrev firstSize (k : ℕ) := 1*3+(count 0 k+4)
abbrev secondSize (k : ℕ) := 4*4+(4+firstSize k)
abbrev thirdSize (k : ℕ) := 16*4+(16+secondSize k)

structure Readers (S R : Type) (q g k : ℕ) where
  w : K
  half : w^(2^16) = -1
  grind : g = 17 ∨ g = 18
  read : Reader k
  first : Control S R q 15 2 13 (firstSize k)
  second : Control S R q 13 3 10 (secondSize k)
  third : Control S R q 12 3 7 (thirdSize k)
  pick : Fin (q+1) → Log (S ⊕ R) → Attempt 13 1

def install {S R : Type} {q g n m k : ℕ} [NeZero k] (pr : Digest)
    (pub : WhirForkPath.Public n m k) (r : Readers S R q g k) : Choices S R q g :=
  ⟨r.w,r.half,r.grind,⟨WhirFirstReader.block pr pub r.read,r.first.dst,r.first.pick⟩,
    r.second,r.third,r.pick⟩

open WhirSharedPath (Instance initialState sourceWord)
open WhirBatchBridge (Data)
open WhirProofLoop (Proof)
open WhirProofRounds (attempt)
open WhirMultiProof (Cache extWord)
open WhirContinuation (Trace one two three endInput)
open WhirMerkleCache (cache)
open WhirSharedMachine (shared)
open WhirFoldTransfer (covered)

variable {S R : Type} {q g : ℕ} (pr : Digest) (l : ℕ) (sc : WhirDynamicSchedule.Schedule S R q g)
    (inst : Instance) (eta : K) (pre : Input) (p : Proof)
    (step : S → OracleMachine.Command S R) (start : S) (u : World) (old : Cache)


open WhirDynamicPlan (Inputs)
open WhirDynamicSchedule (Schedule first second third last loc1 loc2 loc3 build advanceAt)
open WhirNonceLocator (constant Correct beginAt advance)
open WhirSharedMachine (history)
open WhirTotalView (bad)
open WhirProofLoop (startResponse responseAt)
def Steps (tr : Trace) :=
  let aux := WhirFinalPath.Setup.build q (build pr l sc)
  let x := tr.first
  let y := tr.second
  let z := tr.third
  let ctx := inst.commitments.ctx
  let frozen := cache step start q u
  let w1 := extWord ctx 1 frozen p.initial.msg.nextRoot 13 3
  let w2 := extWord ctx 2 frozen p.second.msg.nextRoot 12 3
  let w3 := extWord ctx 3 frozen p.third.msg.nextRoot 13 1
  Exposure pr 0 (constant l) (first sc) sc.first u pre (sourceWord inst old eta)
    step start p.initial x (aux.second.src w1) ∧
  Exposure pr 1 (loc1 pr l) (second sc) sc.second u x.reply.post w1
    step start p.second y (aux.third.src w2) ∧
  Exposure pr 2 (loc2 pr l) (third sc) sc.third u y.reply.post w2
    step start p.third z (aux.last.src w3) ∧
  covered step start q sc.pick 34 (attempt u (endInput pr z tr.last)
    p.final ctx p.third.msg.nextRoot frozen (challenges tr.last)) u

end
noncomputable section
open MeasureTheory
open WhirCarrySchedule (assemble connected recover)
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
    (r : Readers (Machine k) (Option (WhirForkVerifier.Result k)) q g k) (hq : q ≤ 2^128) :
    let l := WhirNonceOffsets.initial pr (publicData ctx (registered (design (jobs stages))))
    let choices := install pr (publicData ctx (registered (design (jobs stages)))) r
    let sc := assemble pr l choices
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
        On (cache machineStep prog q w)
          (r.read o.preEta (view pr o.preEta (prior pr pub) w))
          (required pr o.preEta i old) →
        (∀ tr, (OracleProgram.run (WhirContinuation.program aux fuel i d o.beta o.eta o.post
          p.proof o.table) (shared w)).run.1 = some tr →
          Steps pr l sc i o.eta o.post p.proof machineStep prog w old tr) →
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
  let pub := publicData ctx (registered (design (jobs stages)))
  let l := WhirNonceOffsets.initial pr pub
  let choices := install pr pub r
  let sc := assemble pr l choices
  let cfg := build pr l sc
  let init := WhirLookupRegistration.before pr fuel attempts br ks mode
  let after := fun a p (o : WhirForkVerifier.Output k) =>
    let data := stage pub a p o.batch o.lin o.fold
    WhirContinuation.check (WhirFinalPath.Setup.build q cfg) fuel (inst pub a p data o.beta)
      data o.beta o.eta o.post p.proof o.table
  let before := WhirMultiplicity.prepare (registered (design (jobs stages))) init
  let program := pipeline pr pub before fuel after
  obtain ⟨exc,sz,good⟩ := WhirContinuation.machine pr fuel attempts mode stages ctx q
    left right link cfg hq
  obtain ⟨e,se,he⟩ := WhirFirstCache.sound OracleProgramMachine.step program q pr pub
  refine ⟨(exc ∪ e) ∪ bad,(measure_union_le _ _).trans ?_,?_⟩
  · rw [WhirTotalView.null,add_zero]
    exact (measure_union_le _ _).trans (add_le_add sz se)
  intro w out a p o pub' continuation prog machineStep done old d i c aux P seen tracked
  obtain ⟨safe,valid⟩ := not_or.mp out
  obtain ⟨ne,nc⟩ := not_or.mp safe
  obtain ⟨_,prefixPass,pass⟩ := WhirForkVerifier.segment pr pub q before fuel after w a p o done
  obtain ⟨held,mask,clean⟩ := he w nc a p fuel o prefixPass
  obtain ⟨accepted⟩ := WhirForkVerifier.replay pr pub a p machineStep prog q prefixPass
  have len := WhirNonceOffsets.start pr pub machineStep prog q prefixPass
  have start := WhirFirstReader.init pr pub r.read accepted valid len clean held mask seen
  apply good w ne a p o done
  intro tr ok
  obtain ⟨actual,ran,_⟩ := split pass
  have eq : actual = tr := Option.some.inj (ran.1.symm.trans ok)
  subst actual
  have run := tracked tr ok
  exact recover pr l sc fuel i d o.beta o.eta o.post p.proof o.table machineStep prog w old
    (connected pr l choices) valid len held (WhirAuxMask.opened mask) clean
      accepted.prepared ran ⟨⟨start,run.1⟩,run.2⟩
end
end FormalProof4FHE.HasteBoots.WhirFirstMachine
