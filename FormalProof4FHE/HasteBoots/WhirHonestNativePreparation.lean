module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRootRisk

@[expose] public section
/-! The fixed-plan theorem with concrete v13 key, coefficient and source roots.
Commitment generation, preprocessing and submission are still separate experiments. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativePreparation
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeResult (success publicPlan)
open WhirHonestNativeSources (Bound)
open WhirHonestNativePhysical (recipe)
open WhirHonestNativeContext (initial gap)
open WhirHonestNativeRun (generate)
open WhirHonestNativeSeed (setup ready)
open WhirHonestNativeFreeze (Witness)
open WhirHonestCompleteCollect (sampled picked)
open WhirHonestDecoderPublic (parse)
open WhirHonestStreamProfile (profile)
open WhirPbsRows (Ciphertext)
open WhirGoldFour (K)
open OracleProgram (Program)
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirHonestNativeRegistry (rotation binding)
open WhirHonestNativeKeys (install commitments)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728) (p aux lc rc : Digest)
    (grind : Bool) (cursor : Fin 32265) (memory first second : Memory) (w : World)

local notation "T" => install t w lc rc
local notation "A" => rotation t x y w lc
local notation "B" => commitments t x y w rc

def certified : Prop :=
  ∃ h : Bound T x y A B,
    let v := recipe T x y A B (initial p aux lc rc grind cursor) h memory first second
    let r := setup T x y v
    let ok := ready T x y v
    law {u | ¬ sampled r ok u} ≤ 1 / 2^128 ∧
    ∀ u, sampled r ok u → ∃ seed : Witness (picked r ok u),
      let o := generate T x y v u seed
      (∀ f : ℕ → K, law {z | ¬ success T x y o (binding t x y w lc) gap cursor f z} ≤ 1 / 2^128) ∧
      (∀ q : Program (WhirHonestParentSubmission.Submission (profile o.c)),
        law (WhirHonestParentSubmission.forged (profile o.c) (parse (publicPlan T x y o)) 9 q) ≤
          1 / 2^80) ∧
      (∀ (X : Type) (q : Program X) (submit : X → WhirHonestStreamDesign.Request),
        law (WhirHonestParentChecked.forged (profile o.c) (parse (publicPlan T x y o)) 9 q submit) ≤
          1 / 2^80)

theorem fixed :
    law {u | ¬ certified t x y p aux lc rc grind cursor memory first second u} ≤ 1 / 2^460 := by
  refine le_trans (measure_mono ?_) (WhirHonestNativeRootRisk.bound t x y lc rc)
  intro u bad h
  apply bad
  refine ⟨h,WhirHonestNativeRun.preprocessing ..,?_⟩
  intro z hit
  obtain ⟨seed,complete,sound,checked⟩ := WhirHonestNativeGenerated.generated
    (install t u lc rc) x y p aux lc rc grind cursor (rotation t x y u lc)
    (commitments t x y u rc) h memory first second z hit
  exact ⟨seed,complete (binding t x y u lc),sound,checked⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestNativePreparation
