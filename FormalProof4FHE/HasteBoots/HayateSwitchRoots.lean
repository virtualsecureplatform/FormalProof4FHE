module
public import FormalProof4FHE.HasteBoots.HayateSwitchCertified
public import FormalProof4FHE.HasteBoots.HayateSwitchOptimized

@[expose] public section
/-! Concrete Goldilocks roots printed by the recursive Rust examples. The cross-language check matches each root and schedule entry. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign

def liveRoots : Fin 6 → Goldilocks
  | 0 => 1532612707718625687
  | 1 => 455906449640507599
  | 2 => 3511170319078647661
  | 3 => 12380578893860276750
  | 4 => 16207902636198568418
  | 5 => 17492915097719143606

theorem liveHalf : ∀ i, liveRoots i ^ (2 ^ halfBits i) = -1 := by
  intro i
  fin_cases i
  · change (1532612707718625687 : ZMod 18446744069414584321) ^ (4096 : ℕ) = -1
    reduce_mod_char
  · change (455906449640507599 : ZMod 18446744069414584321) ^ (1024 : ℕ) = -1
    reduce_mod_char
  · change (3511170319078647661 : ZMod 18446744069414584321) ^ (524288 : ℕ) = -1
    reduce_mod_char
  · change (12380578893860276750 : ZMod 18446744069414584321) ^ (65536 : ℕ) = -1
    reduce_mod_char
  · change (16207902636198568418 : ZMod 18446744069414584321) ^ (8192 : ℕ) = -1
    reduce_mod_char
  · change (17492915097719143606 : ZMod 18446744069414584321) ^ (2048 : ℕ) = -1
    reduce_mod_char


theorem live_interactive : setupBound (Guaranteed liveRoots) :=
  interactive_checked liveRoots liveHalf


end
end FormalProof4FHE.HasteBoots.HayateSwitch
