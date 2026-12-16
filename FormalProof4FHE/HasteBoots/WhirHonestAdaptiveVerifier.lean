module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveExtraction
public import FormalProof4FHE.HasteBoots.WhirCausalVerifier

@[expose] public section
/-! Specialize adaptive WHIR evidence to the original PBS verifier program
after collection, with its own stage registration and prelude. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveVerifier
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Prelude before)
open WhirLiftTerminal (Stage jobs)
open WhirTerminalMachine (design)
open WhirGkrCircuit (registered)
open WhirMultiplicity (prepare publicData)
open WhirConcreteDomain (geometry)
open WhirAuxFork (Parent)
open WhirForkVerifier (stage inst)
open WhirGroundQueries (answer)
open WhirCacheAgreement (oldAt)
open WhirSharedSumcheck (etaTag)
open WhirRepresentative (step)
open WhirSharedMachine (history)
open WhirHonestQueryState (State collectState)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
noncomputable section


structure Selection (br ks : Setup) (index n m k : ℕ) where
  fuel : ℕ
  attempts : ℕ
  mode : Prelude br ks index k
  stages : Parent → Stage br ks n m k

variable {br ks : Setup} {index n m k : ℕ} [NeZero k] {X : Type}
    (pow18 : Bool) (pr ctx : Digest) (q : ℕ) (pre : OracleProgram.Program X)
    (choose : X → Selection br ks index n m k)

def program := OracleProgram.bind pre fun x =>
  let s := choose x
  WhirCausalVerifier.program pow18 pr q s.fuel s.attempts s.mode s.stages ctx

def verified (w : World) :=
  let s := choose (answer pre w)
  let pub := publicData ctx (registered (design (jobs s.stages)))
  let joint := program pow18 pr ctx q pre choose
  ∀ a p o, (history (step k) q joint w).1 = .inr (some (a,p,o)) →
    let old := oldAt (step k) joint q pr etaTag o.preEta w
    let d := stage pub a p o.batch o.lin o.fold
    let i := inst pub a p d o.beta
    let cfg := WhirCausalVerifier.setup pow18 pr q s.stages ctx
    WhirForkPath.Evidence (step k) joint q (WhirContinuation.markers (k := k) ctx) w
      (WhirFinalPath.Setup.build q cfg) i old d o.beta o.eta ∧
    WhirCausalVerifier.RoundReport pow18 pr q s.fuel s.stages ctx joint w a p o

theorem machine (guarded : WhirHonestNonceScope.Guarded pre) (hq : q ≤ 2^46) :
    ∃ e : Set World, law e ≤ WhirRoundChain.price q (if pow18 then 18 else 17) ∧
      ∀ w ∉ e, verified pow18 pr ctx q pre choose w := by
  let pick : X → WhirHonestJointPlan.Setup n m k (if pow18 then 18 else 17) := fun x =>
    let s := choose x
    let reg := registered (design (jobs s.stages))
    ⟨publicData ctx reg,geometry pow18,s.fuel,
      prepare reg (before pr s.fuel s.attempts br ks s.mode)⟩
  obtain ⟨e,se,he⟩ := WhirHonestAdaptiveExtraction.machine pre pick pr ctx q (geometry pow18) guarded hq
  refine ⟨e,se,?_⟩
  intro w out a p o done
  obtain ⟨ev,r,hit,chain⟩ := he w out a p o done
  exact ⟨ev,r,hit.2,chain⟩

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q h : ℕ} (aux : Auxiliary S R Q h) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

theorem state (select : State → Selection br ks index n m k) (hq : q ≤ 2^46) :
    ∃ e : Set World, law e ≤ 1 / 2^(67 + (if pow18 then 18 else 17)) ∧ ∀ w ∉ e,
      verified pow18 pr ctx q (collectState u recipes space aux l fields) select w := by
  obtain ⟨e,se,he⟩ := machine pow18 pr ctx q _ select
    (WhirHonestNonceState.guarded u recipes space aux l fields) hq
  exact ⟨e,se.trans (min_le_left _ _),he⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveVerifier
