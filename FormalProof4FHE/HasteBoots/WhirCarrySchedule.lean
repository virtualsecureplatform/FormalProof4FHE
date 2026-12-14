module
public import FormalProof4FHE.HasteBoots.WhirCarry

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCarrySchedule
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

structure Control (S R : Type) (q b k d r : ℕ) where
  dst : Input → View r → Root d
  pick : Fin (q+1) → Log (S ⊕ R) → Ticket r b k

abbrev size2 (ph : Phase S R q 15 2 13 1) := 4*4+(4+WhirDynamicPlan.count 1 ph.toBlock)
abbrev size3 (ph : Phase S R q 15 2 13 1) := 16*4+(16+size2 ph)

structure Choices (S R : Type) (q g : ℕ) where
  w : K
  half : w^(2^16) = -1
  grind : g = 17 ∨ g = 18
  first : Phase S R q 15 2 13 1
  second : Control S R q 13 3 10 (size2 first)
  third : Control S R q 12 3 7 (size3 first)
  pick : Fin (q+1) → Log (S ⊕ R) → Attempt 13 1

def Connected (sc : WhirDynamicSchedule.Schedule S R q g) :=
  let setup := build pr l sc
  sc.second.toBlock = follow (loc1 pr l) setup.first 13 3 ∧
  sc.third.toBlock = follow (loc2 pr l) setup.second 12 3 ∧
  sc.last = follow (loc3 pr l) setup.third 13 1

variable (c : Choices S R q g)
def geo0 : Geometry 15 2 13 106 g :=
  ⟨_,aux14 (0 : Fin 4),WhirFoldTransfer.scheduled 0,WhirOrdinary.all_checked.2.2.2.2 (0 : Fin 4),
    by decide +kernel,_,c.half,c.grind⟩

def geo1 : Geometry 13 3 10 78 g :=
  ⟨_,aux14 (1 : Fin 4),WhirFoldTransfer.scheduled 1,WhirOrdinary.all_checked.2.2.2.2 (1 : Fin 4),
    by decide +kernel,_,WhirFinalPath.square 15 _ c.half,c.grind⟩

def geo2 : Geometry 12 3 7 47 g :=
  ⟨_,aux14 (2 : Fin 4),WhirFoldTransfer.scheduled 2,WhirOrdinary.all_checked.2.2.2.2 (2 : Fin 4),
    by decide +kernel,_,WhirFinalPath.square 14 _ (geo1 c).half,c.grind⟩


def assemble : Schedule S R q g :=
  let x := links pr 0 (constant l) (geo0 c) c.first
  let p : Phase S R q 13 3 10 4 :=
    ⟨follow (loc1 pr l) x 13 3,c.second.dst,c.second.pick⟩
  let y := links pr 1 (loc1 pr l) (geo1 c) p
  let r : Phase S R q 12 3 7 16 :=
    ⟨follow (loc2 pr l) y 12 3,c.third.dst,c.third.pick⟩
  let z := links pr 2 (loc2 pr l) (geo2 c) r
  ⟨c.w,c.half,c.grind,c.first,p,r,follow (loc3 pr l) z 13 1,c.pick⟩

theorem connected : Connected pr l (assemble pr l c) := ⟨rfl,rfl,rfl⟩

def Exposure {N : ℕ} (z : WhirNonceLocator.Locator N) (geo : Geometry b k d t g)
    (ph : Phase S R q b k d N) (u : World) (pre : Input) (word : Word b k)
    (step : S → OracleMachine.Command S R) (start : S)
    (stage : Stage k) (out : Output k) (target : Root d) :=
  let e := WhirDynamicPlan.edge pr round z geo ph
  let v := WhirViewMachine.ticketView round u e pre stage out
  let ticket := WhirProofLoop.chosen round q e pre stage out word v
  ph.dst ticket.pre v = target ∧ coverage step start q ph.dst ph.pick t ticket u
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
  Inputs pr 0 (constant l) (first sc) sc.first u (initialState inst data beta eta) pre (sourceWord inst old eta)
    step start p.initial x (aux.second.src w1) ∧
  Exposure pr 1 (loc1 pr l) (second sc) sc.second u x.reply.post w1
    step start p.second y (aux.third.src w2) ∧
  Exposure pr 2 (loc2 pr l) (third sc) sc.third u y.reply.post w2
    step start p.third z (aux.last.src w3) ∧
  covered step start q sc.pick 34 (attempt u (endInput pr z tr.last)
    p.final ctx p.third.msg.nextRoot frozen (challenges tr.last)) u

theorem drawAt {b k d t round : ℕ} {edge : Edge S R q b k d t g}
    {s : State K} {stage : Stage k} {out : Output k} {log : List Observation}
    {opening : List ℕ → Check Unit}
    (ok : Passed u log (roundProgram round fuel q edge s pre stage opening) out)
    (eq : edge.profile = pr) :
    WhirGamma.completed pr WhirSharedSumcheck.gammaTag out.reply.queries.post.input out.reply.post
      out.reply.gamma (shared u) log := by
  rw [← eq]
  exact WhirCarry.draw ok

theorem recover (link : Connected pr l sc) {tr : Trace} (good : u ∉ bad) (len : pre.length = l)
    (held : WhirCacheAgreement.All inst.commitments old (cache step start q u))
    (mask : WhirAuxMask.Opens old (cache step start q u) inst.maskRoot)
    (clean : ¬ WhirMultiProof.Collision (cache step start q u))
    (prepared : Passed u (history step q start u).2
      (WhirProofProgram.prepare inst.groups inst.commitments p.firstPath.paths.length) tab)
    (pass : Passed u (history step q start u).2
      (WhirContinuation.program (WhirFinalPath.Setup.build q (build pr l sc)) fuel inst data beta eta pre p tab) tr)
    (seen : Steps pr l sc inst data beta eta pre p step start u old tr) :
    WhirContinuation.Reads (WhirFinalPath.Setup.build q (build pr l sc)) inst data beta eta pre p step start u old tr := by
  let aux := WhirFinalPath.Setup.build q (build pr l sc)
  obtain ⟨x,hx,rest⟩ := split pass
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨z,hz,rest⟩ := split rest
  obtain ⟨xs,hl,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  have a := seen.1
  have b := seen.2.1
  have c := seen.2.2.1
  have cover := seen.2.2.2
  let setup := build pr l sc
  have loc0 := beginAt len
  have h1 : Correct (loc1 pr l) x.reply.post := advanceAt pr fuel _ u _ 0 hx rfl loc0
  have h2 : Correct (loc2 pr l) y.reply.post := advanceAt pr fuel _ u _ 1 hy rfl h1
  have h3 : Correct (loc3 pr l) z.reply.post := advanceAt pr fuel _ u _ 2 hz rfl h2
  have pf0 := WhirDynamicPlan.phase pr 0 (constant l) (first sc) sc.first u
    _ _ _ step start _ _ _ good hx loc0 a (startResponse q aux eta p.firstPath x)
    (WhirFoldAnswers.first fuel step start aux inst old eta p.firstPath tab held mask prepared hx)
  have start1 := WhirCarry.transfer (loc1 pr l) setup.first (cfg := aux.second.toConfig)
    link.1 good h1 (drawAt _ fuel _ u hx rfl) pf0.1 pf0.2.2
  have pf1 := WhirDynamicPlan.phase pr 1 (loc1 pr l) (second sc) sc.second u
    _ _ _ step start _ _ _ good hy h1 ⟨start1,b⟩ (responseAt q aux.second y p.secondPath)
    (WhirFoldAnswers.middle 1 fuel aux.second step start p.secondPath clean hy)
  have start2 := WhirCarry.transfer (loc2 pr l) setup.second (cfg := aux.third.toConfig)
    link.2.1 good h2 (drawAt _ fuel _ u hy rfl) pf1.1 pf1.2.2
  have pf2 := WhirDynamicPlan.phase pr 2 (loc2 pr l) (third sc) sc.third u
    _ _ _ step start _ _ _ good hz h2 ⟨start2,c⟩ (responseAt q aux.third z p.thirdPath)
    (WhirFoldAnswers.middle 2 fuel aux.third step start p.thirdPath clean hz)
  have init := WhirCarry.transfer (loc3 pr l) setup.third (cfg := aux.last)
    link.2.2 good h3 (drawAt _ fuel _ u hz rfl) pf2.1 pf2.2.2
  exact ⟨_,_,_,pf0.1,pf1.1,pf2.1,pf0.2.1,pf1.2.1,pf2.2.1,WhirDynamicPlan.terminal pr 3 (loc3 pr l) sc.last
    (last sc) u _ _ _ good hl h3 init,cover⟩

end
noncomputable section
open MeasureTheory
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
    (choices : Choices (Machine k) (Option (WhirForkVerifier.Result k)) q g) (hq : q ≤ 2^128) :
    let l := WhirNonceOffsets.initial pr (publicData ctx (registered (design (jobs stages))))
    let sc := assemble pr l choices
    let cfg := build pr l sc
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
          Steps pr l sc i d o.beta o.eta o.post p.proof machineStep prog w old tr) →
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
  exact recover pr l sc fuel i d o.beta o.eta o.post p.proof o.table machineStep prog w old
    (connected pr l choices) valid (WhirNonceOffsets.start pr pub machineStep prog q prefixPass) held mask clean accepted.prepared ran (tracked tr ok)
end
end FormalProof4FHE.HasteBoots.WhirCarrySchedule
