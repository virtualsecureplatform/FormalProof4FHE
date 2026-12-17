module
public import FormalProof4FHE.HasteBoots.WhirHonestWideChain

@[expose] public section
/-! Apply the joint history bound with the original verifier window for the linear challenge. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWideOpening
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup before)
open WhirTerminalMachine (design)
open WhirLiftTerminal (jobs)
open WhirGkrCircuit (registered)
open WhirMultiplicity (publicData prepare)
open WhirGroundQueries (answer)
open WhirHonestNonceScope (Guarded)
open WhirHonestAdaptiveVerifier (Selection program)
open WhirHonestAdaptiveReport (Gate)
open WhirRepresentative (step)
open WhirSharedMachine (history)
open WhirHonestAdaptiveOpening (gatesWindow)
open WhirConcreteDomain (geometry)
noncomputable section

def price (pow18 : Bool) (q b n : ℕ) := WhirHonestWindowBridge.budget q b n +
  WhirHonestWideChain.price q (if pow18 then 18 else 17)

variable {br ks : Setup} {index n m k : ℕ} [NeZero k] {X : Type}
    (pow18 : Bool) (pr ctx : Digest) (q : ℕ) (pre : OracleProgram.Program X)
    (choose : X → Selection br ks index n m k)

theorem machineWindowFresh (cap : ℕ) (guarded : WhirHonestScalarScope.Fresh pre pr) (hq : q ≤ 2^128) :
    ∃ e : Set World, law e ≤ price pow18 q cap n ∧ ∀ w ∉ e,
      WhirHonestWindowScalar.Fits pre q cap (step k) (program pow18 pr ctx q pre choose) w →
      let s := choose (answer pre w)
      let joint := program pow18 pr ctx q pre choose
      ∀ a p o, (history (step k) q joint w).1 = .inr (some (a,p,o)) →
        Gate pow18 pr ctx q joint s w a p o ∧
        WhirCausalVerifier.RoundReport pow18 pr q s.fuel s.stages ctx joint w a p o := by
  let pick : X → WhirHonestJointPlan.Setup n m k (if pow18 then 18 else 17) := fun x =>
    let s := choose x
    let reg := registered (design (jobs s.stages))
    ⟨publicData ctx reg,geometry pow18,s.fuel,
      prepare reg (before pr s.fuel s.attempts br ks s.mode)⟩
  obtain ⟨e,se,he⟩ := gatesWindow pow18 pr ctx q pre choose cap guarded hq
  obtain ⟨f,sf,hf⟩ := WhirHonestWideChain.direct pre pick pr ctx q (geometry pow18) guarded
  refine ⟨e ∪ f,(measure_union_le _ _).trans (add_le_add se sf),?_⟩
  intro w out fit s joint a p o done
  obtain ⟨ev,r,hit,chain⟩ := hf w (fun h => out (.inr h)) a p o done
  exact ⟨he w (fun h => out (.inl h)) fit a p o done ev,r,hit.2,chain⟩

theorem machineWindow (cap : ℕ) (guarded : Guarded pre) (hq : q ≤ 2^128) :
    ∃ e : Set World, law e ≤ price pow18 q cap n ∧ ∀ w ∉ e,
      WhirHonestWindowScalar.Fits pre q cap (step k) (program pow18 pr ctx q pre choose) w →
      let s := choose (answer pre w)
      let joint := program pow18 pr ctx q pre choose
      ∀ a p o, (history (step k) q joint w).1 = .inr (some (a,p,o)) →
        Gate pow18 pr ctx q joint s w a p o ∧
        WhirCausalVerifier.RoundReport pow18 pr q s.fuel s.stages ctx joint w a p o :=
  machineWindowFresh pow18 pr ctx q pre choose cap (WhirHonestScalarScope.guarded guarded) hq

end
end FormalProof4FHE.HasteBoots.WhirHonestWideOpening
