module
public import FormalProof4FHE.HasteBoots.WhirHonestLocalScope
public import FormalProof4FHE.HasteBoots.WhirHonestWidePrice

@[expose] public section
/-! A single exception covers all PBS claims registered at the returned parent of the selected circuit. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveClaims
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirLookupRegistration (Setup)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (Selection program)
open WhirHonestAdaptivePlan (cost value charge)
open WhirHonestOuterRun (core reindex)
open WhirHonestWideOpening (price)
open WhirHonestLocalScope (freeze agrees clean)
open WhirHonestNonceScope (Guarded)
open WhirPbsRelation (Claim Registered result)
open WhirRepresentative (step)
open WhirSharedMachine (history)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output)
noncomputable section

variable {br ks : Setup} {index n m k : ℕ} [NeZero k] {X : Type}
    (pow18 : Bool) (pr ctx : Digest) (q b : ℕ) (pre : Program X)
    (choose : X → Selection br ks index n m k)

def circuit (s : Selection br ks index n m k) (a : Parent) :=
  WhirMultiplicity.circuit (WhirGkrCircuit.registered
    (WhirTerminalMachine.design (WhirLiftTerminal.jobs s.stages)) a)

def sound (s : Selection br ks index n m k) (a : Parent) :=
  ∀ x : Claim, Registered (circuit s a) x → x.output = result x

def completed (s : Selection br ks index n m k) (w : World) (a : Parent) :=
  ∃ p o, (history (step k) b (core pow18 pr ctx b s) w).1 = .inr (some (a,p,o))

set_option maxHeartbeats 1600000 in
theorem simultaneousFresh (guard : WhirHonestScalarScope.Fresh pre pr) (hq : q ≤ 2^128) :
    ∃ e : Set World, law e ≤ price pow18 q b n ∧ ∀ w ∉ e,
      let s := choose (answer pre w)
      cost pre w + cost (core pow18 pr ctx b s) w ≤ q →
      ∀ a, completed pow18 pr ctx b s w a → sound s a := by
  obtain ⟨e,se,he⟩ := WhirHonestWideOpening.machineWindowFresh pow18 pr ctx q pre choose b guard hq
  refine ⟨e,se,?_⟩
  rintro w out s short a ⟨p,o,hit⟩ x reg
  have exec := (WhirPrefixCongruence.done b _).mp hit
  rw [reindex pow18 pr ctx b q] at exec short
  have full : (history (step k) q (program pow18 pr ctx q pre choose) w).1 =
      .inr (some (a,p,o)) := by
    rw [WhirPrefixCongruence.done]
    let f := fun y => core pow18 pr ctx q (choose y)
    change cost (OracleProgram.bind pre f) w ≤ q ∧
      value (OracleProgram.bind pre f) w = some (a,p,o)
    rw [charge,WhirHonestAdaptivePlan.result]
    exact ⟨short,exec.2⟩
  have fit := WhirHonestWindowTrials.suffix pre q b
    (fun y => core pow18 pr ctx q (choose y)) w exec.1
  obtain ⟨⟨_,ext,_,_,zero,gates⟩,_⟩ := he w out (.inr fit) a p o full
  exact WhirPbsRelation.correct (a := ext.base 0) (g := ext.base 3) ⟨zero,gates⟩ reg

theorem simultaneous (guard : Guarded pre) (hq : q ≤ 2^128) :
    ∃ e : Set World, law e ≤ price pow18 q b n ∧ ∀ w ∉ e,
      let s := choose (answer pre w)
      cost pre w + cost (core pow18 pr ctx b s) w ≤ q →
      ∀ a, completed pow18 pr ctx b s w a → sound s a :=
  simultaneousFresh pow18 pr ctx q b pre choose (WhirHonestScalarScope.guarded guard) hq

def bad (w : World) :=
  let s := choose (answer pre w)
  cost pre w + cost (core pow18 pr ctx b s) w ≤ q ∧
    ∃ a, completed pow18 pr ctx b s w a ∧ ¬ sound s a

def covered (ref w : World) :=
  choose (answer (freeze ref pre) w) = choose (answer pre w) ∧
  cost (freeze ref pre) w ≤ cost pre w

theorem proxyBound {Y : Type} (proxy : Program Y) (pick : Y → Selection br ks index n m k) (guard : Guarded proxy) (hq : q ≤ 2^128) :
    law {w | bad pow18 pr ctx q b pre choose w ∧
      pick (answer proxy w) = choose (answer pre w) ∧ cost proxy w ≤ cost pre w} ≤
      price pow18 q b n := by
  obtain ⟨e,se,he⟩ := simultaneous pow18 pr ctx q b proxy pick guard hq
  refine (measure_mono ?_).trans se
  rintro w ⟨⟨short,a,hit,wrong⟩,eq,le⟩
  by_contra out
  have safe := he w out
  dsimp only at safe
  rw [eq] at safe
  exact wrong (safe ((Nat.add_le_add_right le _).trans short) a hit)

theorem localBound (ref : World) (hq : q ≤ 2^128) :
    law {w | bad pow18 pr ctx q b pre choose w ∧ covered pre choose ref w} ≤
      price pow18 q b n := by
  exact proxyBound pow18 pr ctx q b pre choose (freeze ref pre) choose
    (WhirHonestLocalScope.guarded ref pre) hq

theorem agreement (ref : World) (hq : q ≤ 2^128) :
    law {w | bad pow18 pr ctx q b pre choose w ∧ agrees ref pre w} ≤ price pow18 q b n := by
  refine (measure_mono ?_).trans (localBound pow18 pr ctx q b pre choose ref hq)
  rintro w ⟨hit,ok⟩
  obtain ⟨eq,le⟩ := WhirHonestLocalScope.replay ref pre w ok
  exact ⟨hit,congrArg choose eq,le⟩

theorem cleanRun (hq : q ≤ 2^128) :
    law {w | bad pow18 pr ctx q b pre choose w ∧ clean pre w} ≤ price pow18 q b n := by
  refine (measure_mono ?_).trans (agreement pow18 pr ctx q b pre choose (fun _ => 0) hq)
  exact fun _ h => ⟨h.1,fun o ho => .inl (h.2 o ho)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveClaims
