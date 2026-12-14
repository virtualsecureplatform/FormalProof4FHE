module
public import FormalProof4FHE.HasteBoots.WhirFoldAnswers
public import FormalProof4FHE.HasteBoots.WhirAnswerCache

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAnswerMachine
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedMachine (history shared)
open WhirForkExecution (Check Passed next split returned)
open WhirProofProgram (Base prepare base)
open WhirProofRounds (Final Opening authenticate finish attempt)
open WhirProofLoop (Proof Record Stage Output Prefix Inputs advance execute roundProgram
  startResponse responseAt challenges post shift node saved)
open WhirOodBinding (Auxiliary Node)
open WhirSharedPath (Instance initialState sourceWord)
open WhirBatchBridge (Data)
open WhirInstanceFrame (weights)
open WhirMultiProof (Cache extWord)
open WhirPriorScalars (View)
open WhirAuthenticatedChain (Slot snapshot)
open WhirFinalWeights (rebuild)
open WhirFoldTransfer (covered)
open WhirPublicRounds (Poly)
open WhirSharedSumcheck (State)

open WhirContinuation (Trace one two three endInput Reads check)
open WhirBlockAccess (pointView Boundary Start phase)
open WhirPriorScalars (Ready)
open WhirMerkleCache (cache)


open WhirTotalView (view ready bad prefix_view)
open WhirBlockAccess (Layout read)
open WhirOodBinding (Config Edge Root coverage)
open WhirPublicRounds (states shifts message)
open WhirSharedSumcheck (Shift)
open WhirProofLoop (Word chosen after)
open WhirBoundaryMachine (Boundaries)
open WhirPriorScalars (back)
open MeasureTheory

open WhirViewMachine (ticketView queryView Seed Jump)
open WhirOodBinding (pointTag)
open WhirProofLoop (indexAt)
open WhirFoldAnswers (answers folded)
open WhirShiftMachine (build)

noncomputable section
variable {S R : Type} {q g b k d t : ℕ} (round : ℕ)
    (u : World)

variable (step : S → OracleMachine.Command S R) (start : S)
    (edge : Edge S R q b k d t g)
    (reader : Input → View edge.r → Root d × Shift)
    (s : State K) (pre : Input) (stage : Stage k) (out : Output k)
    (word : Word b k) (response : Fin (2^b) → K) (target : Root d)

def Wiring :=
  let v := ticketView round u edge pre stage out
  let ticket := chosen round q edge pre stage out word v
  ∃ (a : Layout round edge.toConfig) (slot : Fin edge.r),
    a.offset = pre.length ∧
    edge.states = states edge.toConfig (read round edge.toConfig a) ∧ edge.msg = message ∧
    edge.read = (fun key w => (read round edge.toConfig a key w).pending) ∧
    a.init pre (view edge.profile pre edge.plan u) = (word,s) ∧
    edge.plan slot = ⟨pointTag,ticket.pre.length⟩ ∧
    reader = build round edge a slot (answers round edge a) ∧
    edge.dst ticket.pre v = target ∧
    coverage step start q edge.dst edge.pick t ticket u

theorem supply (fuel : ℕ) (good : u ∉ bad)
    {opening : List ℕ → Check Unit} {log : List Observation}
    (ok : Passed u log (roundProgram round fuel q edge s pre stage opening) out)
    (tracked : Wiring round u step start edge reader s pre stage out word target)
    (auth : ∀ i, let pos := indexAt b t out.reply.queries.ordered i
      folded edge.w word (challenges out.trace) pos = response pos) :
    WhirShiftMachine.Opening round u step start edge reader s pre stage out word response target := by
  obtain ⟨a,slot,len,hs,hm,hr,init,pos,wired,link,cover⟩ := tracked
  refine ⟨a,slot,answers round edge a,len,hs,hm,hr,init,pos,wired,link,cover,?_⟩
  rw [WhirFoldAnswers.decoded round fuel edge a ok good len init]
  exact auth

end
noncomputable section
variable {S R : Type} {q g : ℕ} (setup : WhirFinalPath.Setup S R q g)
    (fuel : ℕ) (inst : Instance) (data : Data) (beta eta : K) (pre : Input) (p : Proof)
    (tab : WhirGroupSlots.Table)
    (step : S → OracleMachine.Command S R) (start : S) (u : World) (old : Cache)

def Steps (tr : Trace) :=
  let aux := WhirFinalPath.Setup.build q setup
  let x := tr.first
  let y := tr.second
  let z := tr.third
  let ctx := inst.commitments.ctx
  let frozen := cache step start q u
  let w1 := extWord ctx 1 frozen p.initial.msg.nextRoot 13 3
  let w2 := extWord ctx 2 frozen p.second.msg.nextRoot 12 3
  let w3 := extWord ctx 3 frozen p.third.msg.nextRoot 13 1
  Wiring 0 u step start aux.first setup.first.shift (initialState inst data beta eta)
    pre p.initial x (sourceWord inst old eta)
    (aux.second.src w1) ∧
  Wiring 1 u step start aux.second setup.second.shift (one aux inst data beta eta p x)
    x.reply.post p.second y w1
    (aux.third.src w2) ∧
  Wiring 2 u step start aux.third setup.third.shift (two aux inst data beta eta p x y)
    y.reply.post p.third z w2
    (aux.last.src w3) ∧
  Seed 3 aux.last u z.reply.post w3 (three aux inst data beta eta p x y z) ∧
  covered step start q aux.pick 34 (attempt u (endInput aux.last.profile z tr.last)
    p.final ctx p.third.msg.nextRoot frozen (challenges tr.last)) u

theorem recover {tr : Trace} (good : u ∉ bad)
    (held : WhirCacheAgreement.All inst.commitments old (cache step start q u))
    (mask : WhirAuxMask.Opens old (cache step start q u) inst.maskRoot)
    (clean : ¬ WhirMultiProof.Collision (cache step start q u))
    (prepared : Passed u (history step q start u).2
      (WhirProofProgram.prepare inst.groups inst.commitments p.firstPath.paths.length) tab)
    (pass : Passed u (history step q start u).2
      (WhirContinuation.program (WhirFinalPath.Setup.build q setup) fuel inst data beta eta pre p tab) tr)
    (seen : Steps setup inst data beta eta pre p step start u old tr) :
    WhirShiftMachine.Steps setup inst data beta eta pre p step start u old tr := by
  let aux := WhirFinalPath.Setup.build q setup
  obtain ⟨x,hx,rest⟩ := split pass
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨z,hz,rest⟩ := split rest
  obtain ⟨last,hl,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨a,b,c,init,cover⟩ := seen
  refine ⟨supply 0 u step start aux.first setup.first.shift _ _ _ _ _ _ _ fuel good hx a ?_,
    supply 1 u step start aux.second setup.second.shift _ _ _ _ _ _ _ fuel good hy b ?_,
    supply 2 u step start aux.third setup.third.shift _ _ _ _ _ _ _ fuel good hz c ?_,init,cover⟩
  · exact WhirFoldAnswers.first fuel step start aux inst old eta p.firstPath tab held mask prepared hx
  · exact WhirFoldAnswers.middle 1 fuel aux.second step start p.secondPath clean hy
  · exact WhirFoldAnswers.middle 2 fuel aux.third step start p.thirdPath clean hz

end
noncomputable section
open MeasureTheory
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
open WhirForkExecution (Check)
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
    (cfg : WhirFinalPath.Setup (Machine k) (Option (WhirForkVerifier.Result k)) q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) +
        WhirGkrBooks.risk q (LiftWhirAndGkr.bjListSize b f) (LiftWhirAndGkr.bjListSize b f) +
        (cost q gl b + cost q gr b) + WhirAnswerCache.cost q ∧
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
        (∀ tr, (OracleProgram.run (WhirContinuation.program aux fuel i d o.beta o.eta o.post
          p.proof o.table) (shared w)).run.1 = some tr →
          Steps cfg i d o.beta o.eta o.post p.proof machineStep prog w old tr) →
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
  let init := WhirLookupRegistration.before pr fuel attempts br ks mode
  let after := fun a p (o : WhirForkVerifier.Output k) =>
    let data := stage pub a p o.batch o.lin o.fold
    WhirContinuation.check (WhirFinalPath.Setup.build q cfg) fuel (inst pub a p data o.beta)
      data o.beta o.eta o.post p.proof o.table
  let before := WhirMultiplicity.prepare (registered (design (jobs stages))) init
  let program := pipeline pr pub before fuel after
  obtain ⟨exc,sz,good⟩ := WhirShiftMachine.machine pr fuel attempts mode stages ctx q
    left right link cfg hq
  obtain ⟨e,se,he⟩ := WhirAnswerCache.sound OracleProgramMachine.step program q pr pub
  refine ⟨(exc ∪ e) ∪ bad,(measure_union_le _ _).trans ?_,?_⟩
  · rw [WhirTotalView.null,add_zero]
    exact (measure_union_le _ _).trans (add_le_add sz se)
  intro w out a p o pub' continuation prog machineStep done old d i c aux P tracked
  obtain ⟨safe,valid⟩ := not_or.mp out
  obtain ⟨ne,nc⟩ := not_or.mp safe
  obtain ⟨_,prefixPass,pass⟩ := WhirForkVerifier.segment pr pub q before fuel after w a p o done
  obtain ⟨held,mask,clean⟩ := he w nc a p fuel o prefixPass
  obtain ⟨accepted⟩ := WhirForkVerifier.replay pr pub a p machineStep prog q prefixPass
  apply good w ne a p o done
  intro tr ok
  obtain ⟨actual,ran,_⟩ := split pass
  have eq : actual = tr := Option.some.inj (ran.1.symm.trans ok)
  subst actual
  exact recover cfg fuel i d o.beta o.eta o.post p.proof o.table machineStep prog w old
    valid held mask clean accepted.prepared ran (tracked tr ok)
end
end FormalProof4FHE.HasteBoots.WhirAnswerMachine
