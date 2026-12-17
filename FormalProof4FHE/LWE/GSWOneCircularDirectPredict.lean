import FormalProof4FHE.LWE.GSWOneCircularDirectFlipLaw

/-! # The signed change of one star as a single-bit prediction advantage -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip
open GSWSampling Prediction Interaction Extrapolate BinaryGuessCheck

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (S : Groups n) (v : Fin n) (R : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "U" => UniformInterval.draw q R

def predict (X : Raw) :=
  signedChoice (branch g p S v D true X) (branch g p S v D false X)

noncomputable def bias :=
  𝔼 s, (2 * (Pr[= s v | experiment g p S R s >>= predict g p S v D]).toReal - 1)

theorem conditional (hv : v ∉ S) (s : Bits n) :
    2 * (Pr[= s v | experiment g p S R s >>= predict g p S v D]).toReal - 1 =
      score (Twin.fixed U M s) (observe g p D s S) -
        score (Twin.fixed U M s) (observe g p D s (insert v S)) := by
  have ht := law g p S v R D hv s true
  have hf := law g p S v R D hv s false
  have he : (Pr[= true | experiment g p S R s >>= predict g p S v D]).toReal =
      (score (Twin.fixed U M s) (observe g p D s (enlarge S v s true)) + 1 -
        score (Twin.fixed U M s) (observe g p D s (enlarge S v s false))) / 2 := by
    unfold predict score
    rw [probOutput_congr rfl (evalDist_bind_signedChoice _ _ _), probOutput_true_signedChoice,
      probOutput_congr rfl ht, probOutput_congr rfl hf]
  cases h : s v
  · rw [probOutput_false_eq_sub, probFailure_eq_zero, tsub_zero,
      ENNReal.toReal_sub_of_le probOutput_le_one ENNReal.one_ne_top, ENNReal.toReal_one, he]
    simp [enlarge, h]
    ring
  · rw [he]
    simp [enlarge, h]
    ring

theorem bias_eq (hv : v ∉ S) :
    bias g p S v R D = curve g p U D S - curve g p U D (insert v S) := by
  unfold bias curve
  rw [← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [conditional g p S v R D hv, sub_sub_sub_cancel_right]

noncomputable def layerBias (j : ℕ) :=
  mean (fun T ↦ (∑ v ∈ T, bias g p (T.erase v) v R D) / ((j:ℝ)+1)) (j+1)

theorem layer_eq (j : ℕ) :
    layerBias g p R D j = Square.star (curve g p U D) j := by
  unfold layerBias Square.star mean
  congr 1
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have ht := (Finset.mem_powersetCard.mp hT).2
  dsimp only
  congr 1
  apply Finset.sum_bij (fun v _ ↦ T.erase v)
  · intro v hv
    rw [Finset.mem_powersetCard, Finset.card_erase_of_mem hv, ht]
    exact ⟨Finset.erase_subset _ _, by omega⟩
  · intro u hu v hv he
    by_contra h
    have : u ∈ T.erase v := Finset.mem_erase.mpr ⟨h,hu⟩
    rw [← he] at this
    exact Finset.notMem_erase _ _ this
  · intro W hw
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hw
    have h : (T \ W).card = 1 := by rw [Finset.card_sdiff_of_subset hs, ht, hc]; omega
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp h
    obtain ⟨hvT,hvW⟩ := Finset.mem_sdiff.mp (show v ∈ T \ W by simp [hv])
    refine ⟨v,hvT,Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro u hu
      obtain ⟨hne,huT⟩ := Finset.mem_erase.mp hu
      by_contra hn
      exact hne (Finset.mem_singleton.mp (hv ▸ Finset.mem_sdiff.mpr ⟨huT,hn⟩))
    · rw [Finset.card_erase_of_mem hvT, ht, hc]; omega
  · intro v hv
    rw [bias_eq _ _ _ _ _ _ (Finset.notMem_erase _ _), Finset.insert_erase hv]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip
