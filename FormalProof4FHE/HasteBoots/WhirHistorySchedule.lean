module
public import FormalProof4FHE.HasteBoots.WhirDecodedReader

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHistorySchedule
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirMultiProof (Cache targets extWord)
open WhirOodBinding (Root Ticket coverage source)
open WhirDigestReads (On)
open WhirGateWire (tailBytes ordinal)
open WhirPriorScalars (View)
open WhirProofRounds (key Message)
open WhirProofLoop (Stage Output Word after chosen)
open WhirSchedule (Geometry)
open WhirGoldFour (K)
open WhirClassicalRounds (aux14)
open WhirFirstMachine (Readers firstSize secondSize thirdSize install)
open WhirJointQueries (Log)
open WhirFoldTransfer (Attempt)
open WhirDynamicSchedule (Schedule build first second third last loc1 loc2)
open WhirNonceLocator (constant)
open WhirDynamicPlan (Phase edge)
open WhirCarrySchedule (assemble Exposure)
open WhirViewMachine (ticketView)
open WhirForkPath (Public)
noncomputable section


open WhirRootReader (Read dest)
open WhirDynamicSchedule (loc3)
open WhirDynamicPlan (links Block)
open WhirTicketReplay (pick finalPick Known KnownLast)
open WhirCarry (follow)

variable {S R : Type} {g k n m : ℕ}

structure Inputs (g k : ℕ) where
  w : K
  half : w^(2^16) = -1
  grind : g = 17 ∨ g = 18
  initial : WhirFirstReader.Reader k
  first : Read (firstSize k)
  second : Read (secondSize k)
  third : Read (thirdSize k)

variable (a : Inputs g k)

def geo0 : Geometry 15 2 13 106 g :=
  ⟨_,aux14 (0 : Fin 4),WhirFoldTransfer.scheduled 0,WhirOrdinary.all_checked.2.2.2.2 (0 : Fin 4),
    by decide +kernel,_,a.half,a.grind⟩
def geo1 : Geometry 13 3 10 78 g :=
  ⟨_,aux14 (1 : Fin 4),WhirFoldTransfer.scheduled 1,WhirOrdinary.all_checked.2.2.2.2 (1 : Fin 4),
    by decide +kernel,_,WhirFinalPath.square 15 _ a.half,a.grind⟩
def geo2 : Geometry 12 3 7 47 g :=
  ⟨_,aux14 (2 : Fin 4),WhirFoldTransfer.scheduled 2,WhirOrdinary.all_checked.2.2.2.2 (2 : Fin 4),
    by decide +kernel,_,WhirFinalPath.square 14 _ (geo1 a).half,a.grind⟩
def geo3 : Geometry 13 1 6 34 g :=
  ⟨_,aux14 (3 : Fin 4),WhirFoldTransfer.scheduled 3,WhirOrdinary.all_checked.2.2.2.2 (3 : Fin 4),
    by decide +kernel,_,WhirFinalPath.square 13 _ (geo2 a).half,a.grind⟩


variable [NeZero k] (pr : Digest) (pub : Public n m k) (l : ℕ)
    (step : S → OracleMachine.Command S R) (q : ℕ)

def schedule : Schedule S R q g :=
  let x := WhirFirstReader.block pr pub a.initial
  let ph0 : Phase S R q 15 2 13 1 :=
    ⟨x,dest pub.ctx 0 (geo1 a) a.first,pick pr 0 (constant l) x step q 106⟩
  let y := follow (loc1 pr l) (links pr 0 (constant l) (geo0 a) ph0) 13 3
  let ph1 : Phase S R q 13 3 10 4 :=
    ⟨y,dest pub.ctx 1 (geo2 a) a.second,pick pr 1 (loc1 pr l) y step q 78⟩
  let z := follow (loc2 pr l) (links pr 1 (loc1 pr l) (geo1 a) ph1) 12 3
  let ph2 : Phase S R q 12 3 7 16 :=
    ⟨z,dest pub.ctx 2 (geo3 a) a.third,pick pr 2 (loc2 pr l) z step q 47⟩
  let endBlock := follow (loc3 pr l) (links pr 2 (loc2 pr l) (geo2 a) ph2) 13 1
  ⟨a.w,a.half,a.grind,ph0,ph1,ph2,endBlock,finalPick pr (loc3 pr l) endBlock step q⟩

theorem connected : WhirCarrySchedule.Connected pr l (schedule a pr pub l step q) :=
  ⟨rfl,rfl,rfl⟩

theorem installed : WhirAutomatic.Installed pr l (schedule a pr pub l step q) step :=
  ⟨rfl,rfl,rfl,rfl⟩

open WhirSharedPath (Instance)
open WhirProofLoop (Proof)
open WhirContinuation (Trace endInput)
open WhirMerkleCache (cache)

variable (inst : Instance) (pre : Input) (p : Proof) (start : S) (u : World)

def Steps (tr : Trace) :=
  let sc := schedule a pr pub l step q
  let aux := WhirFinalPath.Setup.build q (build pr l sc)
  let x := tr.first
  let y := tr.second
  let z := tr.third
  let frozen := cache step start q u
  let v0 := ticketView 0 u aux.first pre p.initial x
  let v1 := ticketView 1 u aux.second x.reply.post p.second y
  let v2 := ticketView 2 u aux.third y.reply.post p.third z
  WhirDecodedReader.Extension pub.ctx 1 frozen (a.first (key 0 p.initial.msg (after pre x)) v0)
    p.initial.msg.nextRoot 13 3 ∧
  Known pr 0 (constant l) sc.first.toBlock step start q 106 p.initial x sc.first.dst pre u ∧
  WhirDecodedReader.Extension pub.ctx 2 frozen (a.second (key 1 p.second.msg (after x.reply.post y)) v1)
    p.second.msg.nextRoot 12 3 ∧
  Known pr 1 (loc1 pr l) sc.second.toBlock step start q 78 p.second y sc.second.dst x.reply.post u ∧
  WhirDecodedReader.Extension pub.ctx 3 frozen (a.third (key 2 p.third.msg (after y.reply.post z)) v2)
    p.third.msg.nextRoot 13 1 ∧
  Known pr 2 (loc2 pr l) sc.third.toBlock step start q 47 p.third z sc.third.dst y.reply.post u ∧
  KnownLast pr (loc3 pr l) sc.last step start q z.reply.post (endInput pr z tr.last) p.final u

theorem recover (eq : inst.commitments.ctx = pub.ctx) {tr : Trace}
    (seen : Steps a pr pub l step q pre p start u tr) :
    WhirAutomatic.Steps pr l (schedule a pr pub l step q) inst pre p step start u tr := by
  let aux := WhirFinalPath.Setup.build q (build pr l (schedule a pr pub l step q))
  let final := cache step start q u
  obtain ⟨x,cx,y,cy,z,cz,last⟩ := seen
  refine ⟨⟨?_,cx⟩,⟨?_,cy⟩,⟨?_,cz⟩,last⟩
  · rw [eq]
    exact WhirDecodedReader.linked pub.ctx 0 (geo1 a) a.first final p.initial.msg (after pre tr.first)
      (ticketView 0 u aux.first pre p.initial tr.first) x
  · have hit := WhirDecodedReader.linked pub.ctx 1 (geo2 a) a.second final p.second.msg
      (after tr.first.reply.post tr.second)
      (ticketView 1 u aux.second tr.first.reply.post p.second tr.second) y
    rw [eq]
    exact hit
  · have hit := WhirDecodedReader.linked pub.ctx 2 (geo3 a) a.third final p.third.msg
      (after tr.second.reply.post tr.third)
      (ticketView 2 u aux.third tr.second.reply.post p.third tr.third) z
    rw [eq]
    exact hit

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
    (r : Inputs g k) (hq : q ≤ 2^128) :
    let l := WhirNonceOffsets.initial pr (publicData ctx (registered (design (jobs stages))))
    let sc := schedule r pr (publicData ctx (registered (design (jobs stages)))) l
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
            (r.initial o.preEta (view pr o.preEta (prior pr pub) w)) o.eta) →
        (∀ tr, (OracleProgram.run (WhirContinuation.program aux fuel i d o.beta o.eta o.post
          p.proof o.table) (shared w)).run.1 = some tr →
          Steps r pr pub l machineStep q o.post p.proof prog w tr) →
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
  let sc := schedule r pr pub l (@OracleProgramMachine.step (Option (WhirForkVerifier.Result k))) q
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
  have final := WhirDecodedReader.base_of_on pr pub (fun _ _ => cache machineStep prog q w)
    accepted clean held mask (fun _ _ _ => Iff.rfl)
  have start := WhirDecodedReader.init pr pub r.initial accepted valid len (seen final)
  apply good w ne a p o done
  intro tr ok
  obtain ⟨actual,ran,_⟩ := split pass
  have eq : actual = tr := Option.some.inj (ran.1.symm.trans ok)
  subst actual
  have run := tracked tr ok
  exact WhirAutomatic.recover pr l sc fuel i d o.beta o.eta o.post p.proof o.table machineStep prog w old
    (connected r pr pub l machineStep q) (installed r pr pub l machineStep q) start valid len held (WhirAuxMask.opened mask) clean
      accepted.prepared ran (recover r pr pub l machineStep q i o.post p.proof prog w rfl run)
end
end FormalProof4FHE.HasteBoots.WhirHistorySchedule
