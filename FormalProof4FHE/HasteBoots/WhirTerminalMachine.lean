module
public import FormalProof4FHE.HasteBoots.WhirTerminalWire

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirTerminalMachine
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Prelude branch parent before verify)
open WhirForkExecution (Check Passed returned)
open WhirGkrLink (Connected Checked)
open WhirGkrCircuit (registered Verified)
open WhirSharedMachine (history)
open WhirTerminalCircuit (Layout built)
open WhirTerminalWire (Message Aligned Recorded)
open WhirGkrTerminal (Valid)
noncomputable section

structure Job (br ks : Setup) (n m k : ℕ) where
  layout : Layout br ks n m k
  left : Message layout.left.data
  right : Message layout.right.data

variable {br ks : Setup} {n m k g index : ℕ} (pr : Digest) (fuel attempts : ℕ)
    (mode : Prelude br ks index k) (job : WhirAuxFork.Parent → Job br ks n m k)

def design (a : WhirAuxFork.Parent) := built (job a).layout

def Link :=
  ∀ w, WhirLookupRegistration.Allowed pr fuel attempts br ks mode w → ∀ log st l x r y o,
    Passed w log mode.initial (st,l) →
    Passed w log (verify br pr fuel attempts (branch br st l)) x →
    Passed w log (mode.second st l x) r →
    Passed w log (verify ks pr fuel attempts (branch ks st r)) y →
    Passed w log (mode.finish st l x r y) o →
    let t := job (parent br ks st l r o)
    Aligned t.layout.left.data t.left pr fuel attempts w log (branch br st l) x t.layout.plan.left ∧
    Aligned t.layout.right.data t.right pr fuel attempts w log (branch ks st r) y t.layout.plan.right

def Logged :=
  ∀ w, WhirLookupRegistration.Allowed pr fuel attempts br ks mode w → ∀ log st l x r y o,
    Passed w log mode.initial (st,l) →
    Passed w log (verify br pr fuel attempts (branch br st l)) x →
    Passed w log (mode.second st l x) r →
    Passed w log (verify ks pr fuel attempts (branch ks st r)) y →
    Passed w log (mode.finish st l x r y) o →
    let t := job (parent br ks st l r o)
    WhirTerminalWire.Logged t.layout.left.data t.left pr fuel attempts w log (branch br st l) x t.layout.plan.left ∧
    WhirTerminalWire.Logged t.layout.right.data t.right pr fuel attempts w log (branch ks st r) y t.layout.plan.right

theorem of_link (link : Link pr fuel attempts mode job) :
    Logged pr fuel attempts mode job := by
  intro w allowed log st l x r y o hi hx hr hy ho
  obtain ⟨left,right⟩ := link w allowed log st l x r y o hi hx hr hy ho
  exact ⟨WhirTerminalWire.logged _ _ _ _ _ _ _ _ _ _ left hx,
    WhirTerminalWire.logged _ _ _ _ _ _ _ _ _ _ right hy⟩

theorem logged_connected (link : Logged pr fuel attempts mode job) :
    Connected pr fuel attempts mode (design job) := by
  intro w allowed log st l x r y o hi hx hr hy ho
  obtain ⟨left,right⟩ := link w allowed log st l x r y o hi hx hr hy ho
  exact ⟨⟨_,fun _ => left⟩,⟨_,fun _ => right⟩⟩

theorem connected (link : Link pr fuel attempts mode job) :
    Connected pr fuel attempts mode (design job) :=
  logged_connected _ _ _ _ _ (of_link _ _ _ _ _ link)

def Seen (w : World) (log : List Observation) (t : Job br ks n m k) :=
  Recorded t.layout.left.data t.left pr fuel w log t.layout.plan.left ∧
  Recorded t.layout.right.data t.right pr fuel w log t.layout.plan.right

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

theorem logged_accepted {w : World} {log : List Observation} {a : WhirAuxFork.Parent} {p : Wire k}
    (conn : Logged pr fuel attempts mode job)
    (ok : Passed w log (prepare (registered (design job)) (before pr fuel attempts br ks mode)) (a,p)) :
    Seen pr fuel w log (job a) := by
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
  exact ⟨WhirTerminalWire.from_log _ _ _ _ _ _ _ _ _ _ left,
    WhirTerminalWire.from_log _ _ _ _ _ _ _ _ _ _ right⟩

theorem accepted {w : World} {log : List Observation} {a : WhirAuxFork.Parent} {p : Wire k}
    (conn : Link pr fuel attempts mode job)
    (ok : Passed w log (prepare (registered (design job)) (before pr fuel attempts br ks mode)) (a,p)) :
    Seen pr fuel w log (job a) :=
  logged_accepted _ _ _ _ _ (of_link _ _ _ _ _ conn) ok

variable (ctx : Digest)
variable [NeZero k] (q : ℕ) (after : WhirAuxFork.Parent → Wire k → Output k → Check Unit)
theorem machine (link : Logged pr fuel attempts mode job)
    (markers : Fin 8 → WhirAuthenticatedChain.Slot (Machine k) (Option (Result k)))
    (cfg : WhirFinalPath.Setup (Machine k) (Option (Result k)) q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) ∧
      ∀ w ∉ exc, ∀ (a : WhirAuxFork.Parent) (p : Wire k) (o : Output k),
        let pub := publicData ctx (registered (design job))
        let program := pipeline pr pub (prepare (registered (design job)) (before pr fuel attempts br ks mode)) fuel after
        let machineStep := @OracleProgramMachine.step (Option (Result k))
        (history machineStep q program w).1 = .inr (some (a,p,o)) →
        let old := oldAt machineStep program q pr etaTag o.preEta w
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        let c := circuit (registered (design job) a)
        let aux := WhirFinalPath.Setup.build q cfg
        let P := pack i old d o.beta
        WhirForkPath.Evidence machineStep program q markers w aux i old d o.beta o.eta →
        Seen pr fuel w (history machineStep q program w).2 (job a) ∧
        Checked pr fuel attempts w (history machineStep q program w).2 (design job a).left ∧
        Checked pr fuel attempts w (history machineStep q program w).2 (design job a).right ∧
        (∀ j, WhirMultiProof.metadata i.commitments.ctx old (i.commitments.roots j) = p.groups j) ∧
        ∃ e : Extraction (P.frame aux.first.toConfig),
          (cross e P.weights P.sent).actual = P.sent ∧
          ((terminal c (result o.batch)).bind (e.base 0) (e.base 3)).Consistent ∧
          (∀ j, (c.equations j).value (e.base 0) (e.base 3) = 0) ∧
          Correct c (e.base 0) (e.base 3) ∧
          Separated (registered (design job) a).br 1 (e.base 0) (e.base 1) ∧
          Separated (registered (design job) a).ks 2 (e.base 0) (e.base 2) ∧
          Verified (design job a) (e.base 0) (e.base 1) (e.base 2) ∧
          Valid (design job a).left (job a).layout.left.data (e.base 0) ∧
          Valid (design job a).right (job a).layout.right.data (e.base 0) := by
  obtain ⟨exc,size,good⟩ := WhirGkrLink.machine pr fuel attempts mode (design job) ctx q after
    (logged_connected pr fuel attempts mode job link) markers cfg hq
  refine ⟨exc,size,?_⟩
  intro u out a p o pub prog st done old data i c aux P run
  have head := (WhirForkVerifier.segment pr pub q
    (prepare (registered (design job)) (before pr fuel attempts br ks mode)) fuel after u a p o done).1
  have seen := logged_accepted pr fuel attempts mode job link head
  obtain ⟨l,r,metadata,e,cross',term,zero,ok,left,right,verified⟩ := good u out a p o done run
  exact ⟨seen,l,r,metadata,e,cross',term,zero,ok,left,right,verified,
    WhirTerminalCircuit.terminal (job a).layout _ _ zero⟩
end
end FormalProof4FHE.HasteBoots.WhirTerminalMachine
