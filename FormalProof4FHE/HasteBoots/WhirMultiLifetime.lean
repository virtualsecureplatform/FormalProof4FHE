module
public import FormalProof4FHE.HasteBoots.WhirMultiDiscount
public import FormalProof4FHE.HasteBoots.WhirMultiCapacity
public import FormalProof4FHE.HasteBoots.WhirMultiRaw
public import FormalProof4FHE.HasteBoots.WhirMultiReuse

@[expose] public section
/-! Work versus submission limits for the same raw-oracle game. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiLifetime
open WhirMultiSecurity (breach)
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

theorem discount (W : ℕ) (lo : 1 ≤ W) :
    law (breach t x y c mem first second m tail u attack
      (fun q _ n => q + 13 * n ≤ W ∧ n ≤ 2^34)) ≤ (W : ENNReal) / 2^128 :=
  (transfer _).trans (WhirMultiNative.adaptive t x y c mem first second m tail u attack W
    lo _ (WhirMultiDiscount.down W) (WhirMultiDiscount.valid W))

theorem capacity (W : ℕ) (lo : 1 ≤ W) :
    law (breach t x y c mem first second m tail u attack
      (fun q _ n => q + 256 * n ≤ W ∧ n ≤ 2^41)) ≤ (W : ENNReal) / 2^128 :=
  (transfer _).trans (WhirMultiNative.adaptive t x y c mem first second m tail u attack W
    lo _ (WhirMultiCapacity.down W) (WhirMultiCapacity.valid W))

theorem service (W : ℕ) (lo : 1 ≤ W) :
    law (breach t x y c mem first second m tail u attack
      (fun q v n => q + v + n ≤ W)) ≤ (W : ENNReal) / 2^128 :=
  (transfer _).trans (WhirMultiNative.adaptive t x y c mem first second m tail u attack W
    lo _ (WhirMultiService.down W) (fun _ => WhirMultiService.valid W))

theorem commands (W : ℕ) (lo : 2 ≤ W) :
    law (breach t x y c mem first second m tail u attack
      (fun q v _ => q + v ≤ W)) ≤ (W : ENNReal) / 2^128 :=
  (transfer _).trans (WhirMultiNative.adaptive t x y c mem first second m tail u attack W
    (by omega) _ (WhirMultiRaw.down W) (WhirMultiRaw.valid W lo))

end
end FormalProof4FHE.HasteBoots.WhirMultiLifetime
