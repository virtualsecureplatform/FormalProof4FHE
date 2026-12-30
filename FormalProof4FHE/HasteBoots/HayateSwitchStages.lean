module
public import FormalProof4FHE.HasteBoots.HayateSwitchExtension
public import FormalProof4FHE.HasteBoots.HayateSwitchSampling
public import FormalProof4FHE.HasteBoots.HayateDesignConcrete

@[expose] public section
/-! Each committed stage admits arbitrary received columns and all adaptive replies under the same sample budget. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign WhirParameters

def depth (i : Fin 6) := if i = 0 then 0 else (stage i).folds

theorem depth_le (i : Fin 6) : depth i ≤ (stage i).folds := by
  unfold depth
  split <;> omega

def bits {k m : ℕ} (j : Fin k) : Bits m := fun l => j.val.testBit l.val

theorem bits_inj {k m : ℕ} (le : k ≤ 2^m) : Function.Injective (bits (k := k) (m := m)) := by
  intro x y eq
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < m
  · exact congrFun eq ⟨j,h⟩
  have hi := le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt h))
  rw [Nat.testBit_eq_false_of_lt (x.isLt.trans_le hi),
      Nat.testBit_eq_false_of_lt (y.isLt.trans_le hi)]

variable {E : Type} [Field E] [Fintype E] [Algebra Goldilocks E]
variable (g : Fin 6 → Goldilocks) (a : Setup) (i : Fin 6)

abbrev Input (i : Fin 6) := Fin (stage i).K
abbrev Col (i : Fin 6) := Fin (stage i).N
abbrev Samples (i : Fin 6) (E : Type) := Tape (stage i).K.log2 (stage i).samples E

def code : Col i → (Input i → E) →ₗ[E] E := lifted (g i) (a i)

def idx (i : Fin 6) : Input i → Bits (stage i).K.log2 := bits

theorem idx_inj : Function.Injective (idx i) := bits_inj (all_samples i).1.ge


omit [Fintype E] in
theorem short (b : Basis (Fin 6) Goldilocks E) (ok : Good g a) :
    Short (code (E := E) g a i) (stage i).A (stage i).w := by
  intro d
  refine lift_lists (g i) (a i) b (ok i).2 ?_
  rw [goldilocks_card,← pow_two]
  exact (all_samples i).2.2.2.1

theorem stage_samples (b : Basis (Fin 6) Goldilocks E) (order : Fintype.card E = Profile.q)
    (ok : Good g a) (y : Table (Col i) (depth i) E) :
    (tapes (code g a i) (stage i).A (idx i) (stage i).samples y).card * 2^268 ≤
      Fintype.card (Samples i E) := by
  apply sample_bound (idx_inj i) (short g a i b ok) (depth_le i)
  · rw [Fintype.card_fin]
    exact (all_samples i).2.2.1
  · unfold M
    rw [Fintype.card_fin, order]
    exact (all_samples i).2.2.2.2.2


end
end FormalProof4FHE.HasteBoots.HayateSwitch
