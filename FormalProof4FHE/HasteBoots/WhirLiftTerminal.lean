module
public import FormalProof4FHE.HasteBoots.WhirLiftSource
public import FormalProof4FHE.HasteBoots.WhirTerminalMachine

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLiftTerminal
open WhirLookupRegistration (Setup)
open WhirTerminalMachine (Job)
open WhirTerminalCircuit (built beginAt)
open WhirLiftSource (Target Lift equation RowError Tables)
open WhirAuxBuilder (Linear patchedRow value)
open WhirOtp (Memory)
open WhirGkrCircuit (full spec)
open WhirMultiplicity (circuit equations)
open WhirLookupLayout (slots)
noncomputable section

variable {br ks : Setup} {n m k : ℕ}
abbrev Targets (job : Job br ks n m k) :=
  Target job.layout.left.data ⊕ Target job.layout.right.data

/-- BR checks are registered after BR and before KS. KS checks follow KS.
Other checks can be interleaved in either range. -/
structure Stage (br ks : Setup) (n m k : ℕ) where
  job : Job br ks n m k
  left : Lift job.layout.plan.left job.layout.left.data
  right : Lift job.layout.plan.right job.layout.right.data
  pos : Targets job ↪ Fin n
  brRows : ∀ i, job.layout.plan.left.stage.mult < pos (.inl i) ∧
    (pos (.inl i)).val < job.layout.plan.right.stage.loc.eqBase
  ksRows : ∀ i, job.layout.plan.right.stage.mult < pos (.inr i)

variable (d : Stage br ks n m k)
def row : Targets d.job → Linear m :=
  Sum.elim (equation _ _ d.left) (equation _ _ d.right)

def table := Function.extend d.pos (row d) (fun i =>
  Linear.mk (d.job.layout.plan.template.equations i) (d.job.layout.plan.template.aux i)
    (d.job.layout.plan.template.gate i))

def fill : Job br ks n m k :=
  let p := d.job.layout.plan
  let t := { p.template with
    equations := fun i => (table d i).row
    aux := fun i => (table d i).aux
    gate := fun i => (table d i).gate }
  ⟨⟨{ p with template := t },d.job.layout.left,d.job.layout.right⟩,d.job.left,d.job.right⟩

variable (i : Targets d.job)

theorem outside :
    let p := d.job.layout.plan
    (p.left.stage.mult.val < (d.pos i).val ∧ (d.pos i).val < p.right.stage.loc.eqBase) ∨
    p.right.stage.mult.val < (d.pos i).val := by
  cases i with
  | inl t => exact .inl (d.brRows t)
  | inr t => exact .inr (d.ksRows t)

theorem free : ¬ ∃ j, (full (built (fill d).layout)).pos j = d.pos i := by
  have h := outside d i
  have lm := d.job.layout.plan.left.equations
  have rm := d.job.layout.plan.right.equations
  have ord := d.job.layout.plan.equations
  rintro ⟨(⟨r,j⟩|⟨r,j⟩)|(⟨r,j⟩|⟨r,j⟩),eq⟩
  all_goals
    have e := congrArg Fin.val eq
    have hr := r.isLt
    have hj := j.isLt
  · change d.job.layout.plan.left.stage.loc.eqBase + 3*r.val + j.val = (d.pos i).val at e
    omega
  · change d.job.layout.plan.right.stage.loc.eqBase + 3*r.val + j.val = (d.pos i).val at e
    omega
  · change d.job.layout.plan.left.stage.loc.eqBase + 3*slots br.keys + 2*r.val + j.val = (d.pos i).val at e
    omega
  · change d.job.layout.plan.right.stage.loc.eqBase + 3*slots ks.keys + 2*r.val + j.val = (d.pos i).val at e
    omega

theorem free_terminal : ¬ ∃ j, WhirTerminalCircuit.location (fill d).layout j = d.pos i := by
  rintro ⟨j,eq⟩
  have h := outside d i
  have ord := d.job.layout.plan.equations
  have range := WhirTerminalCircuit.bounds d.job.layout j
  change WhirTerminalCircuit.location d.job.layout j = _ at eq
  dsimp only [beginAt] at range
  rw [eq] at range
  have rm := d.job.layout.plan.right.equations
  omega

theorem installed :
    (circuit (spec (built (fill d).layout))).equations (d.pos i) = (row d i).row := by
  have h := outside d i
  have ord := d.job.layout.plan.equations
  have rm := d.job.layout.plan.right.equations
  let p := built (fill d).layout
  have ne1 : d.pos i ≠ (spec p).brIndex := by
    change d.pos i ≠ d.job.layout.plan.left.stage.mult
    omega
  have ne2 : d.pos i ≠ (spec p).ksIndex := by
    change d.pos i ≠ d.job.layout.plan.right.stage.mult
    omega
  change equations (spec p) _ = _
  rw [equations,ite_eq_right ne1,ite_eq_right ne2]
  change (patchedRow (full p) (WhirTopCircuit.base (WhirGkrCircuit.design p)) _).row = _
  rw [patchedRow,Function.extend_apply' _ _ _ (free d i)]
  change (WhirTerminalCircuit.table (fill d).layout (d.pos i)).row = _
  rw [WhirTerminalCircuit.table,Function.extend_apply' _ _ _ (free_terminal d i)]
  change (table d (d.pos i)).row = _
  rw [table,d.pos.injective.extend_apply]

def Transfer {s : Setup} (c : WhirGkrLayout.Chain s n m) (data : WhirGkrTerminal.Data s)
    (z : Lift c data) (a : Memory) :=
  ∀ (tables : Tables data) (r : WhirTopFraction.Row s),
    WhirGkrTerminal.sum c r a 1 ≠
      WhirGkrTerminal.expected c data r (WhirGkrTerminal.trueValues c data tables) →
    RowError a c data z tables

def Sound (a : Memory) :=
  Transfer _ _ d.left a ∧ Transfer _ _ d.right a

theorem sound (a g : Memory)
    (zero : ∀ j, ((circuit (spec (built (fill d).layout))).equations j).value a g = 0) :
    Sound d a := by
  have ok (t : Targets d.job) : value a g (row d t) = 0 := by
    have ht := zero (d.pos t)
    rw [installed] at ht
    exact ht
  obtain ⟨b,h⟩ := WhirTerminalCircuit.terminal (fill d).layout a g zero
  exact ⟨fun t => WhirLiftSource.transfer a g _ _ d.left t b (fun j => ok (.inl j)),
    fun t => WhirLiftSource.transfer a g _ _ d.right t h (fun j => ok (.inr j))⟩

open InputIndexedOracle NativeTranscript
open WhirTerminalMachine (Logged design Seen)
open WhirGkrLink (Checked)
open WhirGkrCircuit (registered Verified)
open WhirGkrTerminal (Valid)
open WhirLookupRegistration (Prelude before)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirForkExecution (Check)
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

variable {index g : ℕ} (pr : Digest) (fuel attempts : ℕ) (mode : Prelude br ks index k)
    (stages : WhirAuxFork.Parent → Stage br ks n m k)
def jobs (a : WhirAuxFork.Parent) := fill (stages a)

variable (ctx : Digest)
variable [NeZero k] (q : ℕ) (after : WhirAuxFork.Parent → Wire k → Output k → Check Unit)
theorem machine (link : Logged pr fuel attempts mode (jobs stages))
    (markers : Fin 8 → WhirAuthenticatedChain.Slot (Machine k) (Option (Result k)))
    (cfg : WhirFinalPath.Setup (Machine k) (Option (Result k)) q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) ∧
      ∀ w ∉ exc, ∀ (a : WhirAuxFork.Parent) (p : Wire k) (o : Output k),
        let pub := publicData ctx (registered (design (jobs stages)))
        let program := pipeline pr pub (prepare (registered (design (jobs stages))) (before pr fuel attempts br ks mode)) fuel after
        let machineStep := @OracleProgramMachine.step (Option (Result k))
        (history machineStep q program w).1 = .inr (some (a,p,o)) →
        let old := oldAt machineStep program q pr etaTag o.preEta w
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        let c := circuit (registered (design (jobs stages)) a)
        let aux := WhirFinalPath.Setup.build q cfg
        let P := pack i old d o.beta
        WhirForkPath.Evidence machineStep program q markers w aux i old d o.beta o.eta →
        Seen pr fuel w (history machineStep q program w).2 (jobs stages a) ∧
        Checked pr fuel attempts w (history machineStep q program w).2 (design (jobs stages) a).left ∧
        Checked pr fuel attempts w (history machineStep q program w).2 (design (jobs stages) a).right ∧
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
          Sound (stages a) (e.base 0) := by
  obtain ⟨exc,size,good⟩ := WhirTerminalMachine.machine pr fuel attempts mode (jobs stages) ctx q after link markers cfg hq
  refine ⟨exc,size,?_⟩
  intro u out a p o pub prog st done old data i c aux P run
  obtain ⟨seen,l,r,metadata,e,cross',term,zero,ok,left,right,verified,bl,kl⟩ := good u out a p o done run
  exact ⟨seen,l,r,metadata,e,cross',term,zero,ok,left,right,verified,bl,kl,sound (stages a) _ _ zero⟩
end
end FormalProof4FHE.HasteBoots.WhirLiftTerminal
