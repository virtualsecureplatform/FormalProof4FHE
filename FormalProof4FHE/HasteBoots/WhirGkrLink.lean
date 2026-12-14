module
public import FormalProof4FHE.HasteBoots.WhirGkrExecution
public import FormalProof4FHE.HasteBoots.WhirGkrCircuit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGkrLink
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirLookupRegistration (Setup Packet Branch branch verify Start parent Prelude before Agrees)
open WhirDeltaExecution (Built beginChild)
open WhirLookupRetry (challenges)
open WhirLookupLayout (rows)
open WhirLookupTop (frame)
open WhirDeltaParent (deltaTag child)
open WhirForkExecution (Check Passed next returned sampled scalar)
open WhirGkrLayout (Chain Checks)
open WhirGkrExecution (execute draws Wires Draws executed checked)
open WhirTopFraction (Data registration)
open WhirSharedMachine (shared history)
open WhirGkrCircuit (Plan registered Verified)
noncomputable section

variable {s br ks : Setup} {m n k index g : ℕ}

structure Session (s : Setup) where
  wire : Wires s
  terminal : Input → WhirLookupRegistration.Draws s → Draws s → Check Input

variable (pr : Digest) (fuel attempts : ℕ)

/-- Run all layers before appending the terminal source bytes. -/
def segment (u : Session s) (pre : Input) (ds : WhirLookupRegistration.Draws s) : Check Input :=
  next (execute pr fuel u.wire pre) fun mid =>
  next (u.terminal mid.1 ds mid.2) fun suffix =>
  .pure (some (mid.1.drop pre.length ++ suffix))

structure Inputs (s : Setup) where
  top : Data s
  tables : WhirLookupRegistration.Draws s
  layers : Draws s
  delta : K

def inputs (c : Chain s n m) : Inputs s :=
  ⟨c.stage.top,c.stage.draws,draws c,c.stage.delta⟩

variable {w : World} {log : List Observation} {b : Branch s} {x : Built}

/-- Successful branch observations, with the exact prefix at the delta request. -/
def Trace (w : World) (log : List Observation) (b : Branch s) (u : Session s) (x : Built) (v : Inputs s) :=
  v.top = b.top ∧ x.1 = registration s v.top v.tables v.delta ∧
  ∃ first mid suffix post,
    Passed w log (challenges pr fuel attempts _ (rows s.keys) (child pr b.parent w).input)
      (first,v.tables) ∧
    Passed w log (execute pr fuel u.wire (first ++ frame v.top)) (mid,v.layers) ∧
    Passed w log (u.terminal mid v.tables v.layers) suffix ∧
    Passed w log (scalar pr fuel deltaTag (mid ++ suffix)) (post,v.delta)

theorem recorded (u : Session s) (path : b.layers = segment pr fuel u)
    (ok : Passed w log (verify s pr fuel attempts b) x) :
    ∃ v, Trace pr fuel attempts w log b u x v := by
  obtain ⟨t,ht,h⟩ := WhirForkExecution.split ok
  simp only [Passed,beginChild,OracleProgram.run_bind,ObservationReplay.run_bind,
    OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil] at ht
  have eq : t = child pr b.parent w := Option.some.inj (ht.1.symm.trans (WhirDeltaParent.actual _ _ _))
  subst t
  obtain ⟨⟨first,ds⟩,hd,h⟩ := WhirForkExecution.split h
  obtain ⟨rest,hr,h⟩ := WhirForkExecution.split h
  rw [path] at hr
  obtain ⟨⟨mid,ls⟩,hl,hr⟩ := WhirForkExecution.split hr
  obtain ⟨suffix,hs,hr⟩ := WhirForkExecution.split hr
  obtain ⟨⟨post,z⟩,hz,h⟩ := WhirForkExecution.split h
  obtain ⟨weights,_,h⟩ := WhirForkExecution.split h
  rw [← returned h]
  refine ⟨⟨b.top,ds,ls,z⟩,rfl,rfl,first,mid,suffix,post,hd,hl,hs,?_⟩
  have sub := (executed pr fuel u.wire hl).1
  have take := List.prefix_iff_eq_take.mp sub
  have joined : (first ++ frame b.top) ++ mid.drop (first ++ frame b.top).length = mid := by
    exact (congrArg (· ++ mid.drop (first ++ frame b.top).length) take).trans (List.take_append_drop _ _)
  have he := returned hr
  change Passed w log (scalar pr fuel deltaTag (first ++ (frame b.top ++ rest))) (post,z) at hz
  rw [← he,← List.append_assoc,← List.append_assoc,joined] at hz
  exact hz

def Wired (w : World) (log : List Observation) (b : Branch s) (x : Built) (c : Chain s n m) :=
  ∃ u, b.layers = segment pr fuel u ∧
    ∀ v, Trace pr fuel attempts w log b u x v → v = inputs c

theorem linked {c : Chain s n m} (data : Wired pr fuel attempts w log b x c)
    (ok : Passed w log (verify s pr fuel attempts b) x) :
    x.1 = registration s c.stage.top c.stage.draws c.stage.delta ∧
    (∀ i, Checks c i) ∧ ∃ u, Trace pr fuel attempts w log b u x (inputs c) := by
  obtain ⟨u,path,agree⟩ := data
  obtain ⟨v,t⟩ := recorded pr fuel attempts u path ok
  rw [agree v t] at t
  refine ⟨t.2.1,?_,u,t⟩
  obtain ⟨_,_,_,_,_,hl,_⟩ := t.2.2
  exact checked pr fuel u.wire c hl

variable (mode : Prelude br ks index k) (design : WhirAuxFork.Parent → Plan br ks n m k)

def Connected :=
  ∀ w, WhirLookupRegistration.Allowed pr fuel attempts br ks mode w → ∀ log st l x r y o,
    Passed w log mode.initial (st,l) →
    Passed w log (verify br pr fuel attempts (branch br st l)) x →
    Passed w log (mode.second st l x) r →
    Passed w log (verify ks pr fuel attempts (branch ks st r)) y →
    Passed w log (mode.finish st l x r y) o →
    let d := design (parent br ks st l r o)
    Wired pr fuel attempts w log (branch br st l) x d.left ∧
    Wired pr fuel attempts w log (branch ks st r) y d.right

theorem agreement (h : Connected pr fuel attempts mode design) :
    Agrees pr fuel attempts br ks mode (registered design) := by
  intro w allowed log st l x r y o hi hx hr hy ho
  obtain ⟨left,right⟩ := h w allowed log st l x r y o hi hx hr hy ho
  exact ⟨(linked pr fuel attempts left hx).1.symm,(linked pr fuel attempts right hy).1.symm⟩

structure Checked (w : World) (log : List Observation) (c : Chain s n m) : Prop where
  steps : ∀ i, Checks c i
  observed : ∃ (b : Branch s) (u : Session s) (x : Built), Trace pr fuel attempts w log b u x (inputs c)

open WhirMultiplicity (prepare publicData circuit)
open WhirForkVerifier (Machine Result Wire Output pipeline stage inst)
open WhirGateLayout (terminal)
open WhirGateCubic (Correct)
open WhirGateLoop (result)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (pack)
open WhirCacheAgreement (oldAt)
open WhirEtaBase (Extraction cross)
open WhirDeltaGroups (Separated)

theorem accepted {a : WhirAuxFork.Parent} {p : Wire k}
    (conn : Connected pr fuel attempts mode design)
    (ok : Passed w log (prepare (registered design) (before pr fuel attempts br ks mode)) (a,p)) :
    Checked pr fuel attempts w log (design a).left ∧ Checked pr fuel attempts w log (design a).right := by
  obtain ⟨⟨pa,body⟩,h,last⟩ := WhirForkExecution.split ok
  have eq := (Prod.mk.inj (returned last)).1
  subst pa
  obtain ⟨allowed,h⟩ := WhirLookupRegistration.released pr fuel attempts br ks mode h
  obtain ⟨⟨initial,l⟩,hi,h⟩ := WhirForkExecution.split h
  obtain ⟨x,hx,h⟩ := WhirForkExecution.split h
  obtain ⟨r,hr,h⟩ := WhirForkExecution.split h
  obtain ⟨y,hy,h⟩ := WhirForkExecution.split h
  obtain ⟨o,ho,h⟩ := WhirForkExecution.split h
  rw [← (Prod.mk.inj (returned h)).1]
  obtain ⟨left,right⟩ := conn _ allowed _ _ _ _ _ _ _ hi hx hr hy ho
  obtain ⟨_,steps,u,trace⟩ := linked pr fuel attempts left hx
  obtain ⟨_,steps',v,trace'⟩ := linked pr fuel attempts right hy
  exact ⟨⟨steps,_,u,x,trace⟩,⟨steps',_,v,y,trace'⟩⟩

variable (ctx : Digest)
variable [NeZero k] (q : ℕ) (after : WhirAuxFork.Parent → Wire k → Output k → Check Unit)
theorem machine (link : Connected pr fuel attempts mode design)
    (markers : Fin 8 → WhirAuthenticatedChain.Slot (Machine k) (Option (Result k)))
    (cfg : WhirFinalPath.Setup (Machine k) (Option (Result k)) q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) ∧
      ∀ w ∉ exc, ∀ (a : WhirAuxFork.Parent) (p : Wire k) (o : Output k),
        let pub := publicData ctx (registered design)
        let program := pipeline pr pub (prepare (registered design) (before pr fuel attempts br ks mode)) fuel after
        let machineStep := @OracleProgramMachine.step (Option (Result k))
        (history machineStep q program w).1 = .inr (some (a,p,o)) →
        let old := oldAt machineStep program q pr etaTag o.preEta w
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        let c := circuit (registered design a)
        let aux := WhirFinalPath.Setup.build q cfg
        let P := pack i old d o.beta
        WhirForkPath.Evidence machineStep program q markers w aux i old d o.beta o.eta →
        Checked pr fuel attempts w (history machineStep q program w).2 (design a).left ∧
        Checked pr fuel attempts w (history machineStep q program w).2 (design a).right ∧
        (∀ j, WhirMultiProof.metadata i.commitments.ctx old (i.commitments.roots j) = p.groups j) ∧
        ∃ e : Extraction (P.frame aux.first.toConfig),
          (cross e P.weights P.sent).actual = P.sent ∧
          ((terminal c (result o.batch)).bind (e.base 0) (e.base 3)).Consistent ∧
          (∀ j, (c.equations j).value (e.base 0) (e.base 3) = 0) ∧
          Correct c (e.base 0) (e.base 3) ∧
          Separated (registered design a).br 1 (e.base 0) (e.base 1) ∧
          Separated (registered design a).ks 2 (e.base 0) (e.base 2) ∧
          Verified (design a) (e.base 0) (e.base 1) (e.base 2) := by
  obtain ⟨exc,size,good⟩ := WhirGkrCircuit.machine pr fuel attempts mode ctx design q after
    (agreement pr fuel attempts mode design link) markers cfg hq
  refine ⟨exc,size,?_⟩
  intro u out a p o pub prog st done old data i c aux P run
  have head := (WhirForkVerifier.segment pr pub q
    (prepare (registered design) (before pr fuel attempts br ks mode)) fuel after u a p o done).1
  obtain ⟨l,r⟩ := accepted pr fuel attempts mode design link head
  exact ⟨l,r,good u out a p o done run⟩

end
end FormalProof4FHE.HasteBoots.WhirGkrLink
