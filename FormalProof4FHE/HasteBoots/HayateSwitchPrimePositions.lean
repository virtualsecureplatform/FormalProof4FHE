module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeWindow

@[expose] public section
/-! Index arithmetic behind the integer stage specification.
Within a group each low and high lane uses exactly the same twiddle,
with opposite choices of the final operation. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

namespace Schedule
open NativeGoldNtt (stage)

theorem positions {t k : ℕ} (j : ℕ) (hk : k < t) :
    ((2*t*j+k)/(2*t) = j ∧ (2*t*j+k)%t = k ∧ (2*t*j+k)/t%2 = 0) ∧
    ((2*t*j+t+k)/(2*t) = j ∧ (2*t*j+t+k)%t = k ∧ (2*t*j+t+k)/t%2 = 1) := by
  have tp : 0 < t := by omega
  have p : 0 < 2*t := by omega
  have d := Nat.div_eq_of_lt hk
  have m := Nat.mod_eq_of_lt hk
  have r : 2*t*j = t*(2*j) := by ac_rfl
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · rw [Nat.mul_add_div p,Nat.div_eq_of_lt (by omega),Nat.add_zero]
  · rw [r,Nat.mul_add_mod,m]
  · rw [r,Nat.mul_add_div tp,d]; omega
  · rw [Nat.add_assoc,Nat.mul_add_div p,Nat.div_eq_of_lt (by omega),Nat.add_zero]
  · rw [Nat.add_assoc,r,Nat.mul_add_mod,Nat.add_mod_left,m]
  · rw [Nat.add_assoc,r,Nat.mul_add_div tp,Nat.add_div_left _ tp,d]; omega

theorem stage_pairs (log r start j k : ℕ) (w v : List Word)
    (hk : k < 2^r) (hi : 2*2^r*j+2^r+k < 2^log) :
    let p := 2*2^r*j
    let a := wordAt v (p+k)
    let z := NativeGoldSolinas.mul (wordAt v (p+2^r+k)) (wordAt w (start+j))
    wordAt (stage log r start w v) (p+k) = NativeGoldSolinas.add a z ∧
    wordAt (stage log r start w v) (p+2^r+k) = NativeGoldSolinas.sub a z := by
  obtain ⟨⟨l₁,l₂,l₃⟩,r₁,r₂,r₃⟩ := positions j hk
  have lo : 2*2^r*j+k < 2^log := by omega
  dsimp only
  simp only [wordAt,stage,List.getElem?_map,List.getElem?_range lo,List.getElem?_range hi,
    Option.map_some,Option.getD_some,l₁,l₂,l₃,r₁,r₂,r₃,Nat.mul_comm j (2*2^r),
    show 2*2^r*j+k+2^r = 2*2^r*j+2^r+k by omega,
    ite_eq_right (by decide : ¬(1:ℕ) = 0)]
  exact ⟨rfl,trivial⟩

end Schedule

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
