module
public import FormalProof4FHE.HasteBoots.WhirContinuation
public import FormalProof4FHE.HasteBoots.WhirBlockAccess

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirBoundaryMachine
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
noncomputable section

open WhirContinuation (Trace one two three endInput Reads check)
open WhirBlockAccess (pointView Boundary Start phase)
open WhirPriorScalars (Ready)
open WhirMerkleCache (cache)

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g)
    (fuel : ℕ) (inst : Instance) (data : Data) (beta eta : K) (pre : Input) (p : Proof)

variable (tab : WhirGroupSlots.Table)
    (step : S → OracleMachine.Command S R) (start : S) (u : World) (old : Cache)

def Boundaries (tr : Trace) :=
  let x := tr.first
  let y := tr.second
  let z := tr.third
  let ctx := inst.commitments.ctx
  ∃ (v : View aux.first.r) (v' : View aux.second.r) (v'' : View aux.third.r)
    (last : View aux.last.r),
  let frozen := cache step start q u
  let root1 := p.initial.msg.nextRoot
  let root2 := p.second.msg.nextRoot
  let root3 := p.third.msg.nextRoot
  let w1 := extWord ctx 1 frozen root1 13 3
  let w2 := extWord ctx 2 frozen root2 12 3
  let w3 := extWord ctx 3 frozen root3 13 1
  aux.first.dst (WhirProofRounds.key 0 p.initial.msg (WhirProofLoop.after pre x))
      (pointView 0 q aux.first pre p.initial x v) =
    aux.second.src w1 ∧
  aux.second.dst (WhirProofRounds.key 1 p.second.msg (WhirProofLoop.after x.reply.post y))
      (pointView 1 q aux.second x.reply.post p.second y v') =
    aux.third.src w2 ∧
  aux.third.dst (WhirProofRounds.key 2 p.third.msg (WhirProofLoop.after y.reply.post z))
      (pointView 2 q aux.third y.reply.post p.third z v'') =
    aux.last.src w3 ∧
  Boundary 0 step start q aux.first (initialState inst data beta eta) pre p.initial x
    (sourceWord inst old eta) v (startResponse q aux eta p.firstPath x) u ∧
  Boundary 1 step start q aux.second (one aux inst data beta eta p x) x.reply.post p.second y
    w1 v' (responseAt q aux.second y p.secondPath) u ∧
  Boundary 2 step start q aux.third (two aux inst data beta eta p x y) y.reply.post p.third z
    w2 v'' (responseAt q aux.third z p.thirdPath) u ∧
  Ready aux.last.profile (post 1 tr.last z.reply.post) aux.last.plan u last ∧
  Start 3 aux.last z.reply.post last w3
    (three aux inst data beta eta p x y z) ∧
  covered step start q aux.pick 34 (attempt u (endInput aux.last.profile z tr.last)
    p.final ctx root3 frozen (challenges tr.last)) u

theorem recover {tr : Trace}
    (ok : (OracleProgram.run (WhirContinuation.program aux fuel inst data beta eta pre p tab)
      (shared u)).run.1 = some tr)
    (seen : Boundaries aux inst data beta eta pre p step start u old tr) :
    Reads aux inst data beta eta pre p step start u old tr := by
  let prog := WhirContinuation.program aux fuel inst data beta eta pre p tab
  have pass : Passed u (OracleProgram.run prog (shared u)).run.2 prog tr :=
    ⟨ok,List.Sublist.refl _⟩
  obtain ⟨x,hx,rest⟩ := split pass
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨z,hz,rest⟩ := split rest
  obtain ⟨last,hl,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨v,v',v'',vl,a,b,c,px,py,pz,ready,init,cover⟩ := seen
  refine ⟨pointView 0 q aux.first pre p.initial x v,
    pointView 1 q aux.second x.reply.post p.second y v',
    pointView 2 q aux.third y.reply.post p.third z v'',a,b,c,?_,?_,?_,?_,cover⟩
  · exact phase 0 fuel step start q aux.first _ _ _ _ _ v _ hx px
  · exact phase 1 fuel step start q aux.second _ _ _ _ _ v' _ hy py
  · exact phase 2 fuel step start q aux.third _ _ _ _ _ v'' _ hz pz
  · exact WhirBlockAccess.inputs 3 aux.last fuel hl (List.prefix_refl _) ready init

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
        (cost q gl b + cost q gr b) ∧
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
          Boundaries aux i d o.beta o.eta o.post p.proof machineStep prog w old tr) →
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
  obtain ⟨exc,sz,good⟩ := WhirContinuation.machine pr fuel attempts mode stages ctx q
    left right link cfg hq
  refine ⟨exc,sz,?_⟩
  intro w out a p o pub continuation prog machineStep done old d i c aux P tracked
  apply good w out a p o done
  intro tr ok
  exact recover aux fuel i d o.beta o.eta o.post p.proof o.table machineStep prog w old
    ok (tracked tr ok)
end
end FormalProof4FHE.HasteBoots.WhirBoundaryMachine
