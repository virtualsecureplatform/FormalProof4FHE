module
public import FormalProof4FHE.HasteBoots.HayateSwitchNative
public import FormalProof4FHE.HasteBoots.HayateSwitchExtract
public import FormalProof4FHE.HasteBoots.HayateSwitchComplete

@[expose] public section
/-! One setup event suffices for adaptive list extraction and false-claim bounds on both native openings. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Plan Route NativeFields HayateDesign

variable {g : Fin 6 → Goldilocks} {a : Setup} {i : Fin 6}

def Extracts (s : Route (plan (E := Ext) g a i)) (n : ℕ) :=
  ∀ (y : BaseWord i) (w : Input i → Ext) (v : Bits (depth i) → Ext) (u : s.Opening),
    Bounded (2^268) n (s.checkEvent (embed Ext y) w v u (extractionFailure g a i y w v))


def Guaranteed (g : Fin 6 → Goldilocks) (a : Setup) :=
  Both g a ∧ Extracts (switching g a) 8 ∧ Extracts (rotation g a) 25

theorem guarantee (ok : Good g a) : Guaranteed g a := by
  have h := both_legal g a order HayateGoldSix.basis ok
  exact ⟨native ok,
    extracts HayateGoldSix.basis basis_one order ok h.1,
    extracts HayateGoldSix.basis basis_one order ok h.2⟩

theorem interactive : setupBound (Guaranteed roots) :=
  setup_mono gold_setup fun _ => guarantee

theorem interactive_checked (g : Fin 6 → Goldilocks)
    (checked : ∀ i, g i ^ (2 ^ halfBits i) = -1) : setupBound (Guaranteed g) :=
  setup_mono (checked_setup g checked) fun _ => guarantee

theorem extraction_error {s : Route (plan (E := Ext) g a i)} {n : ℕ}
    (ex : Extracts s n) (y : BaseWord i) (w : Input i → Ext) (v : Bits (depth i) → Ext)
    (u : s.Opening) :
    (s.checkEvent (embed Ext y) w v u (extractionFailure g a i y w v)).prob * 2^268 ≤ n := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ex y w v u).sound


end
end FormalProof4FHE.HasteBoots.HayateSwitch
