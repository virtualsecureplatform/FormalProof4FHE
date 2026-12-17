module
public import FormalProof4FHE.HasteBoots.WhirHonestParentReplay

@[expose] public section
/-! Arbitrary adaptive choice of prelude and stages under a public rule at the returned parent. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestParentChoice
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirLookupRegistration (Setup before)
open WhirMultiplicity (publicData prepare)
open WhirGkrCircuit (registered)
open WhirTerminalMachine (design)
open WhirLiftTerminal (jobs)
open WhirAuxFork (Parent)
open WhirForkPath (Public)
open WhirHonestAdaptiveVerifier (Selection)
open WhirHonestAdaptivePlan (cost value charge result)
open WhirHonestOuterRun (core)
open WhirHonestParentReplay (agrees resume respond reached)
open WhirHonestParentPrice (bound)
open WhirHonestParentKernel (run valid)
open WhirHonestAdaptiveClaims (completed sound)
open WhirRepresentative (step)
open WhirSharedMachine (history)
noncomputable section

variable {br ks : Setup} {index n m k : ℕ} [NeZero k] {X : Type}
    (pow18 : Bool) (pr : Digest) (pub : Public n m k) (fuel : ℕ)
    (pre : Program X) (choose : X → Selection br ks index n m k)

def data (s : Selection br ks index n m k) := publicData pub.ctx (registered (design (jobs s.stages)))

def boot (s : Selection br ks index n m k) :=
  prepare (registered (design (jobs s.stages))) (before pr s.fuel s.attempts br ks s.mode)

def produce := OracleProgram.bind pre fun x => boot pr (choose x)

theorem compiled (b : ℕ) (s : Selection br ks index n m k) (h : s.fuel = fuel) :
    core pow18 pr pub.ctx b s =
      run pow18 pr (data pub s) bound fuel (boot pr s) := by
  subst fuel
  rw [WhirHonestOuterRun.reindex pow18 pr pub.ctx b bound]
  unfold core WhirCausalVerifier.program WhirMachineTransfer.original run WhirRepresentative.program
    boot data WhirCausalVerifier.tail WhirContinuation.check WhirRepresentative.run
    WhirRepresentative.setup WhirCausalVerifier.setup
  rfl

set_option maxHeartbeats 1500000 in
theorem lift (b : ℕ) (w : World) (a : Parent)
    (s : Selection br ks index n m k) (eq : choose (value pre w) = s)
    (hf : s.fuel = fuel) (ok : agrees pub (data pub s) a)
    (le : cost pre w + cost (core pow18 pr pub.ctx b s) w ≤ bound)
    (hit : completed pow18 pr pub.ctx b s w a) :
    ∃ p o, (history (step k) bound (run pow18 pr pub bound fuel (produce pr pre choose)) w).1 =
      .inr (some (a,p,o)) := by
  obtain ⟨p,o,h⟩ := hit
  refine ⟨p,o,?_⟩
  rw [WhirPrefixCongruence.done] at h ⊢
  have yes : value (core pow18 pr pub.ctx b s) w = some (a,p,o) := h.2
  rw [compiled pow18 pr pub fuel b s hf,WhirHonestParentReplay.split] at yes le
  rw [result] at yes
  rw [charge] at le
  rw [WhirHonestParentReplay.split]
  let f := resume pow18 pr pub bound fuel
  change cost (OracleProgram.bind (produce pr pre choose) f) w ≤ bound ∧
    value (OracleProgram.bind (produce pr pre choose) f) w = some (a,p,o)
  unfold f
  unfold produce
  rw [charge,charge,result,result,result,eq,Nat.add_assoc]
  cases hboot : value (boot pr s) w with
  | none => rw [hboot] at yes; cases yes
  | some pair =>
    obtain ⟨u,v⟩ := pair
    rw [hboot] at yes le
    have heq : a = u := reached pow18 pr (data pub s) bound fuel u v w (a,p,o) yes
    subst u
    rw [resume,WhirHonestParentReplay.same pow18 pr pub (data pub s) bound fuel a v ok]
    exact ⟨le,yes⟩

theorem simultaneous (b : ℕ) (hn : n ≤ 2^94) :
    ∃ e : Set World, law e ≤ 1 / 2^80 ∧ ∀ w ∉ e,
      let s := choose (value pre w)
      s.fuel = fuel → cost pre w + cost (core pow18 pr pub.ctx b s) w ≤ bound →
      ∀ a, completed pow18 pr pub.ctx b s w a → agrees pub (data pub s) a → sound s a := by
  obtain ⟨e,se,he⟩ := WhirHonestParentKernel.machine pow18 pr pub bound fuel
    (produce pr pre choose) (by decide)
  refine ⟨e,se.trans (WhirHonestParentPrice.full pow18 n hn),?_⟩
  intro w out s hf le a hit ok x reg
  obtain ⟨p,o,h⟩ := lift pow18 pr pub fuel pre choose b w a s rfl hf ok le hit
  apply he w out a p o h x
  rw [ok.2.1]
  exact reg

end
end FormalProof4FHE.HasteBoots.WhirHonestParentChoice
