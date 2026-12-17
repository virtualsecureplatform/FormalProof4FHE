module
public import FormalProof4FHE.HasteBoots.WhirHonestNativePhysical
public import FormalProof4FHE.HasteBoots.WhirHonestNativeResult
public import FormalProof4FHE.HasteBoots.WhirHonestNativeContext

@[expose] public section
/-! Construct a registered instance from a specified preprocessing run.
The fixed-output submission bound still uses a fresh oracle law. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeGenerated
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeResult (Roots success publicPlan)
open WhirHonestNativeSources (Bound)
open WhirHonestNativePhysical (recipe)
open WhirHonestNativeContext (initial gap)
open WhirHonestNativeRun (generate)
open WhirHonestNativeSeed (setup ready settings)
open WhirHonestNativeFreeze (Witness)
open WhirHonestCompleteCollect (sampled picked)
open WhirHonestDecoderPublic (parse)
open WhirHonestStreamProfile (profile)
open WhirPbsRows (Ciphertext)
open WhirGoldFour (K)
open OracleProgram (Program)
open NativeRootMessage (Digest)
open WhirOtp (Memory)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728) (p aux l r : Digest)
    (grind : Bool) (cursor : Fin 32265)
    (a : Fin 18 → Digest) (b : Fin 25 → Digest)
    (h : Bound t x y a b) (memory first second : Memory)

local notation "v" => recipe t x y a b (initial p aux l r grind cursor) h memory first second
local notation "R" => setup t x y v
local notation "ok" => ready t x y v

theorem preprocessing : law {w | ¬ sampled R ok w} ≤ 1 / 2^128 :=
  WhirHonestNativeRun.preprocessing t x y v

theorem generated (w : World) (hit : sampled R ok w) :
    ∃ seed : Witness (picked R ok w),
      let o := generate t x y v w seed
      (∀ (roots : Roots) (f : ℕ → K),
        law {u | ¬ success t x y o roots gap cursor f u} ≤ 1 / 2^128) ∧
      (∀ q : Program (WhirHonestParentSubmission.Submission (profile o.c)),
        law (WhirHonestParentSubmission.forged (profile o.c) (parse (publicPlan t x y o)) 9 q) ≤
          1 / 2^80) ∧
      (∀ (X : Type) (q : Program X) (submit : X → WhirHonestStreamDesign.Request),
        law (WhirHonestParentChecked.forged (profile o.c) (parse (publicPlan t x y o)) 9 q submit) ≤
          1 / 2^80) := by
  obtain ⟨seed⟩ := WhirHonestNativeSample.produce R ok w (settings t x y v) hit
  let o := generate t x y v w seed
  exact ⟨seed,fun roots => WhirHonestNativeResult.honest t x y o roots gap cursor,
    WhirHonestNativeResult.sound t x y o,fun _ => WhirHonestNativeResult.checked t x y o⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeGenerated
