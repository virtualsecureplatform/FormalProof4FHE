module
public import FormalProof4FHE.HasteBoots.HayateSwitchStages
public import FormalProof4FHE.HasteBoots.HayateGoldSix

@[expose] public section
/-! Specialize both the all-prefix sampling theorem and the good setup distribution to the native sextic. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign

abbrev Ext := HayateGoldSix.K

theorem order : Fintype.card Ext = Profile.q := HayateGoldSix.card

def SamplesGood (g : Fin 6 → Goldilocks) (a : Setup) :=
  ∀ i : Fin 6, ∀ y : Table (Col i) (depth i) Ext,
    (tapes (code g a i) (stage i).A (idx i) (stage i).samples y).card * 2^268 ≤
      Fintype.card (Samples i Ext)


theorem native_samples {g : Fin 6 → Goldilocks} {a : Setup} (ok : Good g a) : SamplesGood g a :=
  fun i => stage_samples g a i HayateGoldSix.basis order ok

theorem setup_mono {T : Type} [Fintype T] {P Q : T → Prop}
    (small : setupBound P) (h : ∀ a, P a → Q a) : setupBound Q := by
  have sub : exceptions Q ⊆ exceptions P := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,fun ok => (mem_filter.mp ha).2 (h a ok)⟩
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans small

theorem checked_sampling (g : Fin 6 → Goldilocks) (checked : ∀ i, g i ^ (2 ^ halfBits i) = -1) :
    setupBound (fun a => Good g a ∧ SamplesGood g a) :=
  setup_mono (checked_setup g checked) fun _ h => ⟨h,native_samples h⟩

theorem setup_and_sampling : setupBound (fun a => Good roots a ∧ SamplesGood roots a) :=
  setup_mono gold_setup fun _ h => ⟨h,native_samples h⟩


end
end FormalProof4FHE.HasteBoots.HayateSwitch
