module
public import FormalProof4FHE.HasteBoots.WhirTicketReplay

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAutomatic
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirProofLoop (Word Stage Output Record post challenges execute roundProgram after)
open WhirForkExecution (Check Passed split returned sampled)
open WhirPriorScalars (Request View back)
open WhirOodBinding (Config Edge Root Ticket pointTag coverage)
open WhirFinalPath (Readers Links Setup configure link)
open WhirSharedSumcheck (State alphaTag)
open WhirRowReplay (stride)
open WhirAlphaPlan (width size)
open WhirClassicalRounds (Certificate aux14)
open WhirJointQueries (Log)
open WhirTotalView (view)
open WhirCosetEvaluation (inverses)
open WhirFoldTransfer (vertices Attempt)
open WhirBlockAccess (Layout)
noncomputable section

variable {S R : Type} {q b k d t g : ℕ} (pr : Digest) (round : ℕ)


open WhirDynamicPlan (Phase Block links readers Inputs)
open WhirSchedule (Geometry)
open WhirNonceLocator (constant grow Correct beginAt)
variable (l : ℕ)


open WhirDynamicSchedule (Schedule first second third last loc1 loc2 loc3 build advanceAt)
open WhirCarry (follow transfer)


open WhirTicketReplay (Known KnownLast pick finalPick)

def Installed (sc : Schedule S R q g) (step : S → OracleMachine.Command S R) :=
  sc.first.pick = pick pr 0 (constant l) sc.first.toBlock step q 106 ∧
  sc.second.pick = pick pr 1 (loc1 pr l) sc.second.toBlock step q 78 ∧
  sc.third.pick = pick pr 2 (loc2 pr l) sc.third.toBlock step q 47 ∧
  sc.pick = finalPick pr (loc3 pr l) sc.last step q

variable {N : ℕ} (z : WhirNonceLocator.Locator N) (geo : Geometry b k d t g)
    (ph : Phase S R q b k d N) (u : World) (pre : Input)
    (step : S → OracleMachine.Command S R) (start : S)
    (stage : Stage k) (out : Output k) (target : Root d)

def Need :=
  let e := WhirDynamicPlan.edge pr round z geo ph
  let v := WhirViewMachine.ticketView round u e pre stage out
  ph.dst (WhirProofRounds.key round stage.msg (after pre out)) v = target ∧
    Known pr round z ph.toBlock step start q t stage out ph.dst pre u

theorem inputs {fuel : ℕ} {opening : List ℕ → Check Unit} {word : Word b k} {s : State K}
    (ok : Passed u (WhirSharedMachine.history step q start u).2
      (roundProgram round fuel q (WhirDynamicPlan.edge pr round z geo ph) s pre stage opening) out)
    (good : u ∉ WhirTotalView.bad) (loc : Correct z pre)
    (init : ph.init pre (view pr pre ph.prior u) = (word,s))
    (eq : ph.pick = pick pr round z ph.toBlock step q t)
    (h : Need pr round z geo ph u pre step start stage out target) :
    Inputs pr round z geo ph u s pre word step start stage out target := by
  refine ⟨init,h.1,?_⟩
  rw [eq]
  exact WhirTicketReplay.cover pr round z step start q t stage out geo ph ok good loc init h.2

end
noncomputable section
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
    (fuel : ℕ) (inst : Instance) (data : Data) (beta eta : K) (pre : Input) (p : Proof)
    (tab : WhirGroupSlots.Table)
    (step : S → OracleMachine.Command S R) (start : S) (u : World) (old : Cache)


open WhirDynamicPlan (Inputs)
open WhirDynamicSchedule (Schedule first second third last loc1 loc2 loc3 build advanceAt)
open WhirNonceLocator (constant Correct beginAt advance)
open WhirSharedMachine (history)
open WhirTotalView (bad)
open WhirProofLoop (startResponse responseAt)
open WhirDynamicSchedule (loc3)
open WhirCarrySchedule (drawAt Connected)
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
  Need pr 0 (constant l) (first sc) sc.first u pre
    step start p.initial x (aux.second.src w1) ∧
  Need pr 1 (loc1 pr l) (second sc) sc.second u x.reply.post
    step start p.second y (aux.third.src w2) ∧
  Need pr 2 (loc2 pr l) (third sc) sc.third u y.reply.post
    step start p.third z (aux.last.src w3) ∧
  WhirTicketReplay.KnownLast pr (loc3 pr l) sc.last step start q z.reply.post (endInput pr z tr.last) p.final u

theorem recover (link : Connected pr l sc)
    (picks : Installed pr l sc step)
    (init0 : sc.first.init pre (view pr pre sc.first.prior u) =
      (sourceWord inst old eta,initialState inst data beta eta)) {tr : Trace} (good : u ∉ bad) (len : pre.length = l)
    (held : WhirCacheAgreement.All inst.commitments old (cache step start q u))
    (mask : WhirAuxMask.Opens old (cache step start q u) inst.maskRoot)
    (clean : ¬ WhirMultiProof.Collision (cache step start q u))
    (prepared : Passed u (history step q start u).2
      (WhirProofProgram.prepare inst.groups inst.commitments p.firstPath.paths.length) tab)
    (pass : Passed u (history step q start u).2
      (WhirContinuation.program (WhirFinalPath.Setup.build q (build pr l sc)) fuel inst data beta eta pre p tab) tr)
    (seen : Steps pr l sc inst pre p step start u tr) :
    WhirContinuation.Reads (WhirFinalPath.Setup.build q (build pr l sc)) inst data beta eta pre p step start u old tr := by
  let aux := WhirFinalPath.Setup.build q (build pr l sc)
  obtain ⟨x,hx,rest⟩ := split pass
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨z,hz,rest⟩ := split rest
  obtain ⟨xs,hl,rest⟩ := split rest
  obtain ⟨_,finish,ret⟩ := split rest
  obtain rfl := returned ret
  have a := seen.1
  have b := seen.2.1
  have c := seen.2.2.1
  have lastKnown := seen.2.2.2
  let setup := build pr l sc
  have loc0 := beginAt len
  have h1 : Correct (loc1 pr l) x.reply.post := advanceAt pr fuel _ u _ 0 hx rfl loc0
  have h2 : Correct (loc2 pr l) y.reply.post := advanceAt pr fuel _ u _ 1 hy rfl h1
  have h3 : Correct (loc3 pr l) z.reply.post := advanceAt pr fuel _ u _ 2 hz rfl h2
  have e0 := inputs pr 0 (constant l) (first sc) sc.first u _ step start _ _ _
    hx good loc0 init0 picks.1 a
  have pf0 := WhirDynamicPlan.phase pr 0 (constant l) (first sc) sc.first u
    _ _ _ step start _ _ _ good hx loc0 e0 (startResponse q aux eta p.firstPath x)
    (WhirFoldAnswers.first fuel step start aux inst old eta p.firstPath tab held mask prepared hx)
  have start1 := WhirCarry.transfer (loc1 pr l) setup.first (cfg := aux.second.toConfig)
    link.1 good h1 (drawAt _ fuel _ u hx rfl) pf0.1 pf0.2.2
  have e1 := inputs pr 1 (loc1 pr l) (second sc) sc.second u _ step start _ _ _
    hy good h1 start1 picks.2.1 b
  have pf1 := WhirDynamicPlan.phase pr 1 (loc1 pr l) (second sc) sc.second u
    _ _ _ step start _ _ _ good hy h1 e1 (responseAt q aux.second y p.secondPath)
    (WhirFoldAnswers.middle 1 fuel aux.second step start p.secondPath clean hy)
  have start2 := WhirCarry.transfer (loc2 pr l) setup.second (cfg := aux.third.toConfig)
    link.2.1 good h2 (drawAt _ fuel _ u hy rfl) pf1.1 pf1.2.2
  have e2 := inputs pr 2 (loc2 pr l) (third sc) sc.third u _ step start _ _ _
    hz good h2 start2 picks.2.2.1 c
  have pf2 := WhirDynamicPlan.phase pr 2 (loc2 pr l) (third sc) sc.third u
    _ _ _ step start _ _ _ good hz h2 e2 (responseAt q aux.third z p.thirdPath)
    (WhirFoldAnswers.middle 2 fuel aux.third step start p.thirdPath clean hz)
  have init := WhirCarry.transfer (loc3 pr l) setup.third (cfg := aux.last)
    link.2.2 good h3 (drawAt _ fuel _ u hz rfl) pf2.1 pf2.2.2
  have cover := WhirTicketReplay.terminal pr (loc3 pr l) sc.last step start q good h3
    init hl finish lastKnown
  rw [← picks.2.2.2] at cover
  exact ⟨_,_,_,pf0.1,pf1.1,pf2.1,pf0.2.1,pf1.2.1,pf2.2.1,WhirDynamicPlan.terminal pr 3 (loc3 pr l) sc.last
    (last sc) u _ _ _ good hl h3 init,cover⟩

end
end FormalProof4FHE.HasteBoots.WhirAutomatic
