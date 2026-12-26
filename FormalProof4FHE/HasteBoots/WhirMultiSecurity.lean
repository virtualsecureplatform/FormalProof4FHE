module
public import FormalProof4FHE.HasteBoots.WhirMultiNative
public import FormalProof4FHE.HasteBoots.WhirMultiDomains

@[expose] public section
/-! Adaptive multi-submission security with one raw oracle, including registration. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiSecurity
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

def breach (B : Budget) : Set World :=
  tapes ⁻¹' bad t x y c mem first second m tail u attack B

/-- A single lifetime budget, including queries to both public tags. All
verifier work is free in this statement. -/
theorem sender (W : ℕ) (lo : 1 ≤ W) :
    law (breach t x y c mem first second m tail u attack
      (fun q _ n => q + 256 * n ≤ W ∧ n ≤ 2^38)) ≤ (W : ENNReal) / 2^128 :=
  (transfer _).trans (WhirMultiNative.sender t x y c mem first second m tail u attack W lo)

/-- Parameterized sender bound. The verifier volume includes the final
replay used in the proof. It does not enter the work counter. -/
theorem volume (W V : ℕ) (lo : 1 ≤ W) (room : WhirMultiPrice.Room W V) :
    law (breach t x y c mem first second m tail u attack
      (fun q v n => q + 256 * n ≤ W ∧ v + WhirHonestStreamPrice.cap ≤ V)) ≤
      (W : ENNReal) / 2^128 := by
  apply (transfer _).trans
  apply WhirMultiNative.adaptive t x y c mem first second m tail u attack W lo
  · exact fun _ _ _ _ le h => ⟨(Nat.add_le_add_right le _).trans h.1,h.2⟩
  · exact fun hi r parse s size => WhirMultiSender.envelope r parse s size W V hi room

/-- With public verification commands included, no separate submission
or verifier volume limit is required. -/
theorem total (W : ℕ) (lo : 1 ≤ W) :
    law (breach t x y c mem first second m tail u attack
      (fun q v n => q + v + 256 * n ≤ W)) ≤ (W : ENNReal) / 2^128 :=
  (transfer _).trans (WhirMultiNative.total t x y c mem first second m tail u attack W lo)

theorem original :
    law (breach t x y c mem first second m tail u attack
      (fun q _ n => q + 256 * n ≤ 2^42)) ≤ 1 / 2^86 := by
  have eq : (fun q (_ : ℕ) n => q + 256 * n ≤ 2^42) =
      (fun q (_ : ℕ) n => q + 256 * n ≤ 2^42 ∧ n ≤ 2^38) := by
    funext q v n
    apply propext
    omega
  rw [eq]
  refine (sender t x y c mem first second m tail u attack (2^42) (by decide)).trans ?_
  apply le_of_eq
  rw [Nat.cast_pow,Nat.cast_ofNat,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
      (by positivity) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirMultiSecurity
