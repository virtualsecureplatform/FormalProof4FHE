module
public import FormalProof4FHE.HasteBoots.HayateJointMix
public import FormalProof4FHE.HasteBoots.HayateSwitchRoots

@[expose] public section
/-! Native rate certificate for a single independent mixing vector.
The interactive argument allows up to 1024 rows, independently of the
length chosen for a finite XOF response. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign Profile
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2048

def limit : ℕ := 2^104

theorem arithmetic : ∀ i : Fin 6, let s := stage i
    s.N - s.A + 1 ≤ limit ∧
    (q*s.w).choose 3 * s.K.log2^s.samples * (2*2^268 * (2*2^268) * 1024) ≤
      limit.choose 2 * q^s.samples ∧
    s.w.choose 2 * s.K.log2^s.samples * (2*2^268) ≤ q^s.samples := by
  simp only [chooseThree,Nat.choose_two_right]
  decide +kernel

variable {g : Fin 6 → Goldilocks} {a : Setup} {n : ℕ}
    {i : Fin 6}

theorem short (ok : Good g a) (R : Type) [Fintype R] :
    lists univ (fun j => bundle (R := R) (code (E := Ext) g a i) j) (stage i).A
      (stage i).w := by
  refine lift_lists (g i) (a i) HayateGoldSix.basis (ok i).2 ?_
  rw [goldilocks_card,← pow_two]
  exact (all_samples i).2.2.2.1

abbrev SamplesOK (g : Fin 6 → Goldilocks) (a : Setup) (i : Fin 6)
    (y : Col i → Scales n Ext) (w : Input i → Ext) (z : Samples i Ext) :=
  clean (code g a i) (stage i).A (idx i) y w limit (2^268) z

theorem points (ok : Good g a) (width : n ≤ 1024)
    (y : Col i → Scales n Ext) (w : Input i → Ext) :
    size (fun z => ¬SamplesOK g a i y w z) * 2^268 ≤ Fintype.card (Samples i Ext) := by
  apply clean_bound _ _ _ _ _ (idx_inj i) (short ok _) (short ok _) (by decide +kernel)
  · rw [order]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ width)).trans (arithmetic i).2.1
  · rw [order]
    exact (arithmetic i).2.2

theorem scales (width : n ≤ 1024)
    {y : Col i → Scales n Ext} {w : Input i → Ext} {z : Samples i Ext}
    (ok : SamplesOK g a i y w z) (r : Fin (stage i).samples → Scales n Ext)
    (v : Scales n Ext)
    (no : ¬ ∃ b, accurate (code g a i) (stage i).A (idx i) y w v z r b) :
    size (mixed (code g a i) (stage i).A (idx i) y w v z r) * 2^268 ≤
      Fintype.card (Scales n Ext) := by
  refine pull _ _ _ _ _ _ ?_ ?_ ?_ _ ok r no
  · rw [Fintype.card_fin]; exact (all_samples i).2.2.1.le
  · rw [M,Fintype.card_fin]; exact (arithmetic i).1
  · rw [order]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right limit width)).trans (by decide +kernel)

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
