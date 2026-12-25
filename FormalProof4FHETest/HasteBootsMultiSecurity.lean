module
import all FormalProof4FHE.HasteBoots.WhirMultiSecurity

-- Check the raw single-oracle game, including setup failure and every earlier verdict.
namespace FormalProof4FHE.HasteBoots.MultiSecurityAudit
open WhirMultiRegistration (register)
open WhirMultiNative (good verifier)
open WhirMultiInteraction (succeeds)
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeBlinding (Blinding)
open WhirHonestNativeVeil (Tail)
open WhirGoldFour (K)
open WhirOtp (Memory)
open scoped Classical
open WhirMultiRegistration (Public)
open WhirMultiInteraction (Budget Strategy)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) (mem first second : Memory) (m : ℕ → K) (tail : Tail) (u : Blinding 25)
    (attack : Public → Strategy)


example (W : ℕ) (lo : 1 ≤ W) :
    law {w | let z := WhirMultiDomains.tapes w
             let p := register t x y c.lc c.rc z.1
             let v := verifier t x y c mem first second m tail u p
             ¬ good t x y p ∨ succeeds v.profile v.parse z (attack p)
               (fun q _ n => q + 256 * n ≤ W ∧ n ≤ 2^38)} ≤ (W : ENNReal) / 2^128 := by
  refine (measure_mono ?_).trans
    (WhirMultiSecurity.sender t x y c mem first second m tail u attack W lo)
  rintro w (failed|win)
  · exact Or.inl ⟨failed,Set.mem_univ _⟩
  · exact Or.inr win

example (W : ℕ) (lo : 1 ≤ W) :
    law (WhirMultiSecurity.breach t x y c mem first second m tail u attack
      (fun q v n => q + v + 256 * n ≤ W)) ≤ (W : ENNReal) / 2^128 :=
  WhirMultiSecurity.total t x y c mem first second m tail u attack W lo

end
end FormalProof4FHE.HasteBoots.MultiSecurityAudit
