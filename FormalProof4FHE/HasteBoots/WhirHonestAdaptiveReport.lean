module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveBooks

@[expose] public section
/-! The gate evidence is the only remaining extraction input. The lookup,
GKR and lift events are fixed before choosing the verifier branch. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveReport
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup before)
open WhirLiftTerminal (Stage jobs)
open WhirTerminalMachine (Logged design)
open WhirGkrCircuit (registered)
open WhirMultiplicity (prepare publicData circuit)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output stage inst)
open WhirCacheAgreement (oldAt)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (pack)
open WhirRepresentative (step)
open WhirSharedMachine (history)
open WhirGateLayout (terminal)
open WhirGateCubic (Correct)
open WhirGateLoop (result)
open WhirEtaBase (Extraction cross)
open WhirLiftFreeze (Source)
open WhirHonestAdaptiveVerifier (Selection)
open WhirHonestAdaptiveBooks (Protected)
open WhirForkExecution (Passed)
open WhirCausalVerifier (setup Report)
noncomputable section

variable {br ks : Setup} {index n m k gl gr rl rr h t b f : ℕ} [NeZero k]
    (pow18 : Bool) (pr ctx : Digest) (q : ℕ)
    (prog : OracleProgram.Program (Option (WhirForkVerifier.Result k)))
    (s : Selection br ks index n m k)

def Gate (w : World) (a : Parent) (p : Wire k) (o : Output k) :=
  let machineStep := @OracleProgramMachine.step (Option (WhirForkVerifier.Result k))
  let pub := publicData ctx (registered (design (jobs s.stages)))
  let cfg := setup pow18 pr q s.stages ctx
  let old := oldAt machineStep prog q pr etaTag o.preEta w
  let d := stage pub a p o.batch o.lin o.fold
  let i := inst pub a p d o.beta
  let c := circuit (registered (design (jobs s.stages)) a)
  let aux := WhirFinalPath.Setup.build q cfg
  let P := pack i old d o.beta
  (∀ j, WhirMultiProof.metadata i.commitments.ctx old (i.commitments.roots j) = p.groups j) ∧
  ∃ e : Extraction (P.frame aux.first.toConfig),
    (cross e P.weights P.sent).actual = P.sent ∧
    ((terminal c (result o.batch)).bind (e.base 0) (e.base 3)).Consistent ∧
    (∀ j, (c.equations j).value (e.base 0) (e.base 3) = 0) ∧
    Correct c (e.base 0) (e.base 3)

def Prepared (w : World) (a : Parent) (p : Wire k) (o : Output k) :=
  let reg := registered (design (jobs s.stages))
  let log := (history (step k) q prog w).2
  Passed w log (prepare reg (before pr s.fuel s.attempts br ks s.mode)) (a,p) ∧
  Passed w log (WhirForkVerifier.verify pr (publicData ctx reg) a p s.fuel) o

variable (reference : Parent → Stage br ks n m k)
    (left : Source br gl rl h t b f) (right : Source ks gr rr h t b f)

abbrev config :=
  (WhirFinalPath.Setup.build q (setup pow18 pr q reference ctx)).first.toConfig

private theorem generator :
    (config pow18 pr ctx q reference).w = WhirConcreteDomain.generator := rfl

omit [NeZero k] in
private theorem same {g : ℕ} (c d : WhirOodBinding.Config 15 2 13 106 g)
    (seed : WhirGkrCircuit.Plan br ks n m k) (eq : c.w = d.w) :
    Protected pr ctx q prog index c seed left right = Protected pr ctx q prog index d seed left right := by
  cases c
  cases d
  dsimp only at eq
  cases eq
  rfl

set_option maxHeartbeats 700000 in
theorem report (link : Logged pr s.fuel s.attempts s.mode (jobs s.stages))
    {w : World} {a : Parent} {p : Wire k} {o : Output k}
    (safe : Protected pr ctx q prog index (config pow18 pr ctx q reference)
      (design (jobs reference) WhirForkCache.fallback) left right w)
    (passed : Prepared pr ctx q prog s w a p o)
    (gate : Gate pow18 pr ctx q prog s w a p o) :
    Report (index := index) pow18 pr q s.fuel s.attempts s.stages ctx left right prog w a p o := by
  let job := jobs s.stages
  let reg := registered (design job)
  let seed := design (jobs reference) WhirForkCache.fallback
  let cfg := config pow18 pr ctx q s.stages
  rw [same (index := index) pr ctx q prog left right (config pow18 pr ctx q reference) cfg seed
    ((generator pow18 pr ctx q reference).trans (generator pow18 pr ctx q s.stages).symm)] at safe
  let old := oldAt (step k) prog q pr etaTag o.preEta w
  let data := stage (publicData ctx reg) a p o.batch o.lin o.fold
  let mask := WhirAuxMask.frozenMask old p.root (WhirMultiProof.extValue p.mask)
  obtain ⟨delta,frozen,yl,yr,fl,fr⟩ := safe
  obtain ⟨head,pass⟩ := passed
  obtain ⟨metadata,e,eq,term,zero,ok⟩ := gate
  have conn := WhirTerminalMachine.logged_connected pr s.fuel s.attempts s.mode job link
  have agree := WhirGkrLink.agreement pr s.fuel s.attempts s.mode (design job) conn
  have seen := WhirTerminalMachine.logged_accepted pr s.fuel s.attempts s.mode job link head
  obtain ⟨l,r⟩ := WhirGkrLink.accepted pr s.fuel s.attempts s.mode (design job) conn head
  obtain ⟨bl,kl⟩ := WhirHonestAdaptiveDelta.separate pr ctx q prog br ks index cfg
    s.fuel s.attempts s.mode reg agree delta head pass e eq zero
  have verified := WhirGkrCircuit.verified (design job a) _ _ _ _ ok zero bl kl
  obtain ⟨lv,rv⟩ := WhirTerminalCircuit.terminal (job a).layout _ _ zero
  have sound := WhirLiftTerminal.sound (s.stages a) _ _ zero
  have held := WhirHonestAdaptiveDelta.held pr ctx q prog s.fuel reg delta.1 pass
  obtain ⟨lp,rp⟩ := WhirGkrBooks.both (step k) prog q pr ctx s.fuel s.attempts s.mode s.stages link head
  have cap := WhirGkrTrials.limit (WhirGkrCircuit.design seed)
  refine ⟨seen,l,r,metadata,e,eq,term,zero,ok,bl,kl,verified,lv,rv,sound,?_,?_⟩
  · apply WhirLiftFreeze.reduce left fl
    refine WhirGkrBooks.reduce (data := data) (beta := o.beta) (mask := mask) (cfg := cfg)
      seed.left e rfl held (s.stages a).left _ ((Nat.le_add_right _ _).trans cap) frozen yl lp ?_
    exact fun v => WhirGkrTree.failure _ _ _ _ (s.stages a).left v
      verified.brTop verified.brLayers l.steps lv sound.1
  · apply WhirLiftFreeze.reduce right fr
    refine WhirGkrBooks.reduce (data := data) (beta := o.beta) (mask := mask) (cfg := cfg)
      seed.right e rfl held (s.stages a).right _ ((Nat.le_add_left _ _).trans cap) frozen yr rp ?_
    exact fun v => WhirGkrTree.failure _ _ _ _ (s.stages a).right v
      verified.ksTop verified.ksLayers r.steps rv sound.2

open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (program)
open WhirForkExecution (split returned)

theorem prepared {X : Type} (pre : OracleProgram.Program X)
    (choose : X → Selection br ks index n m k)
    {w : World} {a : Parent} {p : Wire k} {o : Output k}
    (done : (history (step k) q (program pow18 pr ctx q pre choose) w).1 = .inr (some (a,p,o))) :
    Prepared pr ctx q (program pow18 pr ctx q pre choose) (choose (answer pre w)) w a p o := by
  let sel := choose (answer pre w)
  let log := (history (step k) q (program pow18 pr ctx q pre choose) w).2
  have run := WhirForkVerifier.completed q _ w _ done
  rw [Passed,program,OracleProgram.run_bind,ObservationReplay.run_bind] at run
  have h : Passed w log
      (WhirCausalVerifier.program pow18 pr q sel.fuel sel.attempts sel.mode sel.stages ctx) (a,p,o) :=
    ⟨run.1,(List.sublist_append_right _ _).trans run.2⟩
  unfold WhirCausalVerifier.program WhirMachineTransfer.original WhirForkVerifier.pipeline at h
  obtain ⟨⟨u,v⟩,head,h⟩ := split h
  obtain ⟨res,middle,h⟩ := split h
  obtain ⟨⟨⟩,_,h⟩ := split h
  have eq : (u,v,res) = (a,p,o) := returned h
  obtain ⟨rfl,rfl,rfl⟩ := (show u = a ∧ v = p ∧ res = o from by simpa only [Prod.mk.injEq] using eq)
  exact ⟨head,middle⟩

include reference in
theorem simultaneous (index : ℕ) (hq : q ≤ 2^128) :
    ∃ e : Set World, law e ≤ WhirHonestAdaptiveBooks.price q gl gr b f ∧ ∀ w ∉ e,
      ∀ v : Selection br ks index n m k,
      Logged pr v.fuel v.attempts v.mode (jobs v.stages) →
      ∀ a p o, Prepared pr ctx q prog v w a p o → Gate pow18 pr ctx q prog v w a p o →
        Report (index := index) pow18 pr q v.fuel v.attempts v.stages ctx left right prog w a p o := by
  obtain ⟨e,se,he⟩ := WhirHonestAdaptiveBooks.protect pr ctx q prog index
    (config pow18 pr ctx q reference) (design (jobs reference) WhirForkCache.fallback) left right hq
  refine ⟨e,se,?_⟩
  intro w out v link a p o passed gate
  exact report pow18 pr ctx q prog v reference left right link (he w out) passed gate

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveReport
