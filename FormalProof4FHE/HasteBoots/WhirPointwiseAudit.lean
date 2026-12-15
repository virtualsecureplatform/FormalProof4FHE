module
public import FormalProof4FHE.HasteBoots.WhirInputAudit

@[expose] public section
/-! The finished verifier checks table layouts, digest bindings and both
kinds of prelude coverage on every accepting response function. Only the
risk theorem below uses the shared random-oracle distribution. -/
namespace FormalProof4FHE.HasteBoots.WhirPointwiseAudit
noncomputable section
open InputIndexedOracle NativeTranscript
open WhirStageReader (Spec planAt stages)
open WhirMainStages (Machine bits)
open WhirRootRegistration (Registry packets root)
open WhirLookupRegistration (Setup Prelude)
open WhirForkVerifier (Wire Output)
open WhirAuxFork (Parent)
open WhirWireAudit (prog binding ExtractionReport)
open WhirSharedMachine (history shared)
open WhirTableInput (passes parsed groups payload)
open WhirRowAddress (Execution addresses)
open WhirRepresentative (step)
open NativeRootMessage (Digest)

variable {br ks : Setup} {n m k gl gr rl rr index pl pk : ℕ}
    (l : Spec pl rl) (z : Spec pk rr) (pow18 : Bool) (pr : Digest)
    [NeZero k] (q fuel attempts : ℕ) (mode : Prelude br ks index k)
    (reg : Registry l z br ks n m k) (ctx : Digest)
    (u : WhirTableInput.Side gl) (v : WhirTableInput.Side gr)
    (x y : Machine k q) (lc rc : Digest)

def Accepts (w : World) (a : Parent) (p : Wire k) (o : Output k) :=
  (OracleProgram.run (WhirInputAudit.verifier l z pow18 pr q fuel attempts mode reg ctx
    u v x y lc rc) (shared w)).run.1 = some (a,p,o)

def Facts (w : World) (a : Parent) (p : Wire k) (o : Output k) :=
  ∃ (hl : passes u rl (root a) = true) (hr : passes v rr (root a) = true),
    let lp := (parsed u rl _ hl).valid.nonempty
    let rp := (parsed v rr _ hr).valid.nonempty
    let lg := groups u rl lp
    let rg := groups v rr rp
    let wl := payload u rl lp
    let wr := payload v rr rp
    let run := prog l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr
    let obs := (history (step k) q run w).2
    (history (step k) q run w).1 = .inr (some (a,p,o)) ∧
    binding l z pr reg lg rg lc rc wl wr a (WhirMerkleCache.cache (step k) run q w) ∧
    WhirStageAudit.Pair l z pr fuel (packets reg) a w obs ∧
    WhirMuGate.Pair l z pr fuel (packets reg) a w obs ∧
    WhirTerminalMachine.Seen pr fuel w obs (WhirLiftTerminal.jobs (stages l z (packets reg)) a) ∧
    WhirGkrLink.Checked pr fuel attempts w obs
      (WhirTerminalMachine.design (WhirLiftTerminal.jobs (stages l z (packets reg))) a).left ∧
    WhirGkrLink.Checked pr fuel attempts w obs
      (WhirTerminalMachine.design (WhirLiftTerminal.jobs (stages l z (packets reg))) a).right ∧
    Execution (step k) run w lc fuel pr (bits pow18) x _ (packets reg a).left.payload
      (addresses (lg (root a))) ∧
    Execution (step k) run w rc fuel pr (bits pow18) y _ (packets reg a).right.payload
      (addresses (rg (root a)))

theorem deterministic (w : World) (a : Parent) (p : Wire k) (o : Output k)
    (accept : Accepts l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc w a p o) :
    Facts l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc w a p o := by
  obtain ⟨lp,rp,ok,hl,hr⟩ := (WhirInputAudit.accepted l z pow18 pr q fuel attempts mode reg ctx
    u v x y lc rc w _).mp accept
  refine ⟨hl,hr,?_⟩
  let lg := groups u rl lp
  let rg := groups v rr rp
  let wl := payload u rl lp
  let wr := payload v rr rp
  have h := WhirFinishedAudit.run_eq l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr w
  dsimp only at h
  unfold WhirInputAudit.base at ok
  rw [h] at ok
  obtain ⟨hit,bound⟩ := (WhirWireAudit.release_iff l z pow18 pr q fuel attempts mode reg ctx
    lg rg x y lc rc wl wr w a p o).mp ok
  have checks := WhirWireAudit.receipts l z pow18 pr q fuel attempts mode reg ctx
    lg rg x y lc rc wl wr w a p o ok
  let ext := WhirWirePrelude.extend mode (WhirWireAudit.checks l z pow18 pr q fuel reg lg rg x y lc rc wl wr)
  let jobs := WhirLiftTerminal.jobs (stages l z (packets reg))
  have draws := WhirStageAudit.guarded l z pr fuel attempts
    (WhirMuGate.audit l z pr fuel attempts ext (packets reg)) (packets reg) jobs
  have mu := WhirMuGate.guarded l z pr fuel attempts ext (packets reg) jobs
  let guarded := WhirStageAudit.audit l z pr fuel attempts
    (WhirMuGate.audit l z pr fuel attempts ext (packets reg)) (packets reg)
  have link := WhirLocalMachine.linked pr fuel attempts guarded jobs
  have boot := hit
  unfold prog WhirWirePrelude.machine WhirCausalVerifier.program WhirMachineTransfer.original at boot
  have prepared := (WhirForkVerifier.segment pr _ q _ fuel _ w a p o boot).1
  have seen := WhirTerminalMachine.accepted pr fuel attempts _ jobs link prepared
  have paired := WhirGkrLink.accepted pr fuel attempts _ (WhirTerminalMachine.design jobs)
    (WhirTerminalMachine.connected pr fuel attempts _ jobs link) prepared
  exact ⟨hit,bound,WhirStageAudit.accepted l z pr fuel attempts _ (packets reg)
    pow18 q ctx draws a p o hit,WhirMuGate.accepted l z pr fuel attempts _ (packets reg)
    pow18 q ctx mu a p o hit,seen,paired.1,paired.2,checks⟩

theorem accepts_iff (w : World) (a : Parent) (p : Wire k) (o : Output k) :
    Accepts l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc w a p o ↔
    Facts l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc w a p o := by
  refine ⟨deterministic l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc w a p o,?_⟩
  rintro ⟨hl,hr,hit,bound,_⟩
  let lp := (parsed u rl _ hl).valid.nonempty
  let rp := (parsed v rr _ hr).valid.nonempty
  refine (WhirInputAudit.accepted l z pow18 pr q fuel attempts mode reg ctx
    u v x y lc rc w _).mpr ⟨lp,rp,?_,hl,hr⟩
  have h := WhirFinishedAudit.run_eq l z pow18 pr q fuel attempts mode reg ctx
    (groups u rl lp) (groups v rr rp) x y lc rc (payload u rl lp) (payload v rr rp) w
  dsimp only at h
  unfold WhirInputAudit.base
  rw [h]
  exact (WhirWireAudit.release_iff l z pow18 pr q fuel attempts mode reg ctx
    (groups u rl lp) (groups v rr rp) x y lc rc (payload u rl lp) (payload v rr rp) w a p o).mpr
      ⟨hit,bound⟩

/-- This is the only part of the conclusion needing a probability bound. -/
def Extracted (w : World) (a : Parent) (p : Wire k) (o : Output k) :=
  ∃ (hl : passes u rl (root a) = true) (hr : passes v rr (root a) = true),
    let lp := (parsed u rl _ hl).valid.nonempty
    let rp := (parsed v rr _ hr).valid.nonempty
    let lg := groups u rl lp
    let rg := groups v rr rp
    let run := prog l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc
      (payload u rl lp) (payload v rr rp)
    ExtractionReport (index := index) l z pow18 pr q reg ctx lg rg run w a p o

def failure : Set World :=
  {w | ∃ a p o, Accepts l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc w a p o ∧
    ¬ Extracted l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc w a p o}

theorem risk (hq : q ≤ 2^46) (hn : q * n ≤ 2^140)
    (fl : (planAt l pr).Admissible gl) (fr : (planAt z pr).Admissible gr) :
    law (failure l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc) ≤ 1 / 2^80 := by
  obtain ⟨bad,sz,sound⟩ := WhirInputAudit.verified l z pow18 pr q fuel attempts mode reg ctx
    u v x y lc rc hq hn fl fr
  refine le_trans (MeasureTheory.measure_mono ?_) sz
  rintro w ⟨a,p,o,accept,miss⟩
  by_contra outside
  obtain ⟨hl,hr,report,_⟩ := sound w outside a p o accept
  exact miss ⟨hl,hr,report.2.2.2⟩

end
end FormalProof4FHE.HasteBoots.WhirPointwiseAudit
