module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeInstance
public import FormalProof4FHE.HasteBoots.WhirHonestNativeContext

@[expose] public section
/-! Separate oracle experiments for setup and for submissions against the fixed public plan. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeTheorem
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeResult (Roots success publicPlan)
open WhirHonestNativeInstance (Inputs recipe)
open WhirHonestNativeContext (initial gap)
open WhirHonestNativeRun (prepare)
open WhirHonestNativeSeed (setup ready)
open WhirHonestCompleteCollect (sampled)
open WhirHonestDecoderPublic (parse)
open WhirHonestStreamProfile (profile)
open WhirPbsRows (Ciphertext)
open WhirGoldFour (K)
open OracleProgram (Program)
open NativeRootMessage (Digest)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728) (p a l r : Digest)
    (grind : Bool) (cursor : Fin 32265) (u : Inputs)

abbrev seed := recipe (initial p a l r grind cursor) u
local notation "v" => seed p a l r grind cursor u

theorem preprocessing : law {w | ¬ sampled (setup t x y v) (ready t x y v) w} ≤ 1 / 2^128 :=
  WhirHonestNativeRun.preprocessing t x y v

abbrev instanceFor := prepare t x y v
local notation "o" => instanceFor t x y p a l r grind cursor u
local notation "reader" => parse (publicPlan t x y o)

theorem guarantees :
    (∀ (roots : Roots) (f : ℕ → K),
      law {w | ¬ success t x y o roots gap cursor f w} ≤ 1 / 2^128) ∧
    (∀ q : Program (WhirHonestParentSubmission.Submission (profile (o).c)),
      law (WhirHonestParentSubmission.forged (profile (o).c) reader 9 q) ≤ 1 / 2^80) ∧
    (∀ (X : Type) (q : Program X) (submit : X → WhirHonestStreamDesign.Request),
      law (WhirHonestParentChecked.forged (profile (o).c) reader 9 q submit) ≤ 1 / 2^80) :=
  ⟨fun roots => WhirHonestNativeResult.honest t x y o roots gap cursor,
    WhirHonestNativeResult.sound t x y o,fun _ => WhirHonestNativeResult.checked t x y o⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeTheorem
