module
import all FormalProof4FHE.HasteBoots.WhirMultiLifetime

namespace FormalProof4FHE.HasteBoots.LifetimeAudit
open WhirMultiSecurity (breach)
open WhirMultiLifetime (commands discount capacity)
open WhirMultiSchedule (delivered)
open WhirMultiComplete (Job Registry invalid registered)
open WhirMultiHonest (Choice)
open OracleProgram (Program)
open WhirMultiDomains (tapes transfer)
open WhirMultiNative (bad)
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


example (W : ℕ) (lo : 2 ≤ W) :
    law (breach t x y c mem first second m tail u attack
      (fun q v _ => q + v ≤ W)) ≤ (W : ENNReal) / 2^128 :=
  commands t x y c mem first second m tail u attack W lo

example (W : ℕ) (lo : 1 ≤ W) :
    law (breach t x y c mem first second m tail u attack
      (fun q _ n => q + 13 * n ≤ W ∧ n ≤ 2^34)) ≤ (W : ENNReal) / 2^128 :=
  discount t x y c mem first second m tail u attack W lo

example (W : ℕ) (lo : 1 ≤ W) :
    law (breach t x y c mem first second m tail u attack
      (fun q _ n => q + 256 * n ≤ W ∧ n ≤ 2^41)) ≤ (W : ENNReal) / 2^128 :=
  capacity t x y c mem first second m tail u attack W lo

example {N R : ℕ} (jobs : Fin N → Job) (plan : Registry N → Fin R → Fin N → Program Choice)
    (budget : ∀ reg r i w, WhirHonestAdaptivePlan.cost (plan reg r i) w ≤ 2^46) :
    law {z | invalid t c jobs (tapes z).1 ∨
      ∃ choose : World → Fin R → Fin N, ¬ ∀ r,
        let reg := registered t c jobs (tapes z).1
        let i := choose z r
        delivered t c (jobs i) (reg i) (plan reg r i) (tapes z).2} ≤
      (N : ENNReal) * (1 / 2^460) + R * ((N : ENNReal) * (1 / 2^128)) :=
  WhirMultiSchedule.adaptive t c jobs plan budget

end
end FormalProof4FHE.HasteBoots.LifetimeAudit
