module
public import FormalProof4FHE.HasteBoots.WhirTotalView

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirViewMachine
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

noncomputable section
variable {S R : Type} {q g b k d t : ℕ} (round : ℕ)
    (cfg : Config b k d t g) (u : World)

def Seed (pre : Input) (word : Word b k) (s : State K) :=
  ∃ a : Layout round cfg, a.offset = pre.length ∧
    cfg.states = states cfg (read round cfg a) ∧ cfg.msg = message ∧
    cfg.read = (fun key w => (read round cfg a key w).pending) ∧
    a.init pre (view cfg.profile pre cfg.plan u) = (word,s)

theorem seed {pre whole : Input} {word : Word b k} {s : State K}
    (good : u ∉ bad) (sub : pre <+: whole) (init : Seed round cfg u pre word s) :
    Start round cfg pre (view cfg.profile whole cfg.plan u) word s := by
  unfold Start
  rw [prefix_view _ _ _ _ sub good]
  exact init

variable (step : S → OracleMachine.Command S R) (start : S)
    (edge : Edge S R q b k d t g)
    (reader : Input → View edge.r → Root d × Shift)
    (s : State K) (pre : Input) (stage : Stage k) (out : Output k)
    (word : Word b k) (response : Fin (2^b) → K) (target : Root d)

def ticketView :=
  view edge.profile (WhirProofRounds.key round stage.msg (after pre out)) edge.plan u

def queryView := view edge.profile out.reply.queries.post.input edge.plan u

def Jump :=
  let v := ticketView round u edge pre stage out
  let a := chosen round q edge pre stage out word v
  Seed round edge.toConfig u pre word s ∧
  edge.dst a.pre v = target ∧
  coverage step start q edge.dst edge.pick t a u ∧
  reader out.reply.queries.post.input (queryView u edge out) =
    (target,shift q edge s stage out response)

theorem jump (fuel : ℕ) (good : u ∉ bad) (wired : edge.shifts = shifts edge reader)
    {opening : List ℕ → Check Unit} {log : List Observation}
    (ok : Passed u log (roundProgram round fuel q edge s pre stage opening) out)
    (tracked : Jump round u step start edge reader s pre stage out word response target) :
    let v := queryView u edge out
    edge.dst (WhirProofRounds.key round stage.msg (after pre out))
      (pointView round q edge pre stage out v) = target ∧
    Boundary round step start q edge s pre stage out word v response u := by
  obtain ⟨xs,hx,rest⟩ := split ok
  obtain ⟨reply,he,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  have sub := WhirBlockAccess.point_prefix round fuel he
  have initial := (WhirAlphaPlan.reads edge.profile round fuel hx).1
  have top := initial.trans ((List.prefix_append _ _).trans sub)
  have eq := prefix_view edge.profile _ edge.plan u sub good
  obtain ⟨init,link,cover,update⟩ := tracked
  intro v
  have clip : pointView round q edge pre stage ⟨xs,reply⟩ v =
      ticketView round u edge pre stage ⟨xs,reply⟩ := eq
  refine ⟨by rw [clip]; exact link,ready _ _ _ _ good,seed round _ _ good top init,?_,reader,wired,?_⟩
  · rw [clip]
    exact cover
  · rw [clip,link]
    exact update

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
  Jump 0 u step start aux.first setup.first.shift (initialState inst data beta eta)
    pre p.initial x (sourceWord inst old eta) (startResponse q aux eta p.firstPath x)
    (aux.second.src w1) ∧
  Jump 1 u step start aux.second setup.second.shift (one aux inst data beta eta p x)
    x.reply.post p.second y w1 (responseAt q aux.second y p.secondPath)
    (aux.third.src w2) ∧
  Jump 2 u step start aux.third setup.third.shift (two aux inst data beta eta p x y)
    y.reply.post p.third z w2 (responseAt q aux.third z p.thirdPath)
    (aux.last.src w3) ∧
  Seed 3 aux.last u z.reply.post w3 (three aux inst data beta eta p x y z) ∧
  covered step start q aux.pick 34 (attempt u (endInput aux.last.profile z tr.last)
    p.final ctx p.third.msg.nextRoot frozen (challenges tr.last)) u

theorem recover {tr : Trace} (good : u ∉ bad)
    (ok : (OracleProgram.run (WhirContinuation.program (WhirFinalPath.Setup.build q setup)
      fuel inst data beta eta pre p tab) (shared u)).run.1 = some tr)
    (seen : Steps setup inst data beta eta pre p step start u old tr) :
    Boundaries (WhirFinalPath.Setup.build q setup) inst data beta eta pre p step start u old tr := by
  let aux := WhirFinalPath.Setup.build q setup
  let prog := WhirContinuation.program aux fuel inst data beta eta pre p tab
  have pass : Passed u (OracleProgram.run prog (shared u)).run.2 prog tr :=
    ⟨ok,List.Sublist.refl _⟩
  obtain ⟨x,hx,rest⟩ := split pass
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨z,hz,rest⟩ := split rest
  obtain ⟨last,hl,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨a,b,c,init,cover⟩ := seen
  obtain ⟨l1,p1⟩ := jump 0 u step start aux.first setup.first.shift _ _ _ _ _ _ _ fuel good rfl hx a
  obtain ⟨l2,p2⟩ := jump 1 u step start aux.second setup.second.shift _ _ _ _ _ _ _ fuel good rfl hy b
  obtain ⟨l3,p3⟩ := jump 2 u step start aux.third setup.third.shift _ _ _ _ _ _ _ fuel good rfl hz c
  have top := (WhirAlphaPlan.reads aux.last.profile 3 fuel hl).1
  exact ⟨_,_,_,_,l1,l2,l3,p1,p2,p3,ready _ _ _ _ good,seed 3 _ u good top init,cover⟩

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
  obtain ⟨exc,sz,good⟩ := WhirBoundaryMachine.machine pr fuel attempts mode stages ctx q
    left right link cfg hq
  refine ⟨exc ∪ bad,(measure_union_le _ _).trans ?_,?_⟩
  · rw [WhirTotalView.null,add_zero]
    exact sz
  intro w out a p o pub continuation prog machineStep done old d i c aux P tracked
  have safe : w ∉ exc ∧ w ∉ bad := not_or.mp out
  apply good w safe.1 a p o done
  intro tr ok
  exact recover cfg fuel i d o.beta o.eta o.post p.proof o.table machineStep prog w old
    safe.2 ok (tracked tr ok)
end
end FormalProof4FHE.HasteBoots.WhirViewMachine
