import FormalProof4FHE.LWE.GSWOneCircularSwitchMixedRandom

/-! # Repeated random block erasures for the genuine stored key -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random
open Restriction Prediction Interaction Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters GSWSampling GSWSelfKey GSWQuadraticPreimageGSW


variable {n m d : ℕ} (U : Groups n → Groups m) (F : Groups m → ℝ)

noncomputable def moment (d j : ℕ) (R : Groups m) :=
  ∑ C, Interaction.coeff F C * rate U d C ^ j * monomialAt C R

theorem initial (d : ℕ) (R : Groups m) : moment U F d 0 R = F R := by
  simp only [moment,pow_zero,mul_one]
  exact (Interaction.expand F R).symm

theorem step (hd : d ≤ n) (j : ℕ) (R : Groups m) :
    moment U F d (j+1) R = moment U F d j R -
      𝔼 S ∈ Interaction.layer n d, moment U F d j (R \ U S) := by
  have hn : (Interaction.layer n d).Nonempty := by
    rw [← Finset.card_pos,Interaction.count]
    exact Nat.choose_pos hd
  have he (C : Groups m) (S : Groups n) :
      monomialAt C (R \ U S) = (1 - touch U C S) * monomialAt C R := by
    have hx : C ⊆ R \ U S ↔ C ⊆ R ∧ Disjoint C (U S) := by
      simp [Finset.subset_iff,Finset.disjoint_left,forall_and]
    by_cases hc : C ⊆ R <;> by_cases hu : Disjoint C (U S) <;>
      simp [monomialAt,touch,hx,hc,hu]
  unfold moment
  rw [Finset.expect_sum_comm,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  simp_rw [he]
  rw [← Finset.mul_expect,← Finset.expect_mul,Finset.expect_sub_distrib,Finset.expect_const hn,
    ← rate,pow_succ]
  ring

theorem approximate {b : ℝ} (hd : d ≤ n)
    (hf : ∀ S ∈ Interaction.layer n d, ∀ R : Groups m, Disjoint R (U S) → |F R| ≤ b)
    (j : ℕ) (R : Groups m) :
    |F R - moment U F d j R| ≤ (2^j - 1)*b := by
  induction j generalizing R with
  | zero => simp [initial]
  | succ j ih =>
    have hn : (Interaction.layer n d).Nonempty := by
      rw [← Finset.card_pos,Interaction.count]
      exact Nat.choose_pos hd
    have hh : |𝔼 S ∈ Interaction.layer n d, moment U F d j (R \ U S)| ≤ 2^j*b := by
      refine (Finset.abs_expect_le _ _).trans (Finset.expect_le hn fun S hs ↦ ?_)
      have hu := hf S hs (R \ U S) (Finset.disjoint_left.mpr fun _ h ↦ (Finset.mem_sdiff.mp h).2)
      have ht := ih (R \ U S)
      linarith [(abs_le.mp (abs_abs_sub_abs_le (F (R \ U S)) (moment U F d j (R \ U S)))).1]
    rw [step U F hd,sub_sub_eq_add_sub,add_sub_right_comm,pow_succ]
    exact (abs_add_le _ _).trans ((add_le_add (ih R) hh).trans_eq (by ring))

variable {r : ℕ → ℕ} {P : Polynomial ℕ} (A : ∀ k, ViewObserver k)

abbrev groups (k : ℕ) := group (n := dimension k) (native k) (publicSamples k)

def draws (k : ℕ) := Nat.log 2 (k+1)

noncomputable def value (r : ℕ → ℕ) (k : ℕ) :=
  ∑ C, Interaction.coeff (retained A k) C * rate (groups k) (r k) C ^ draws k

theorem control (hl : Hard r) (hd : Small A P) (hr : ∀ k, r k ≤ dimension k) :
    ∃ b : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (b k)) ∧
      ∀ k R, |retained A k R -
        moment (groups k) (retained A k) (r k) (draws k) R| ≤ b k := by
  obtain ⟨b,hb,h⟩ := uniform_menu P 1 hl
  refine ⟨fun k ↦ (2^(draws k)-1)*b k,?_,?_⟩
  · refine negligible_of_le ?_ (negligible_polynomial_mul hb (Polynomial.X + 1))
    intro k
    rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
      ENNReal.ofReal_mul (by have : (1:ℝ) ≤ 2^draws k := one_le_pow₀ (by norm_num); linarith)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    refine (sub_le_self _ zero_le_one).trans ?_
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
  intro k R
  refine approximate _ _ (hr k) ?_ _ _
  intro S hs C hc
  have hs' : r k ≤ S.card := (Finset.mem_powersetCard.mp hs).2.ge
  let e := Interaction.layout hs'
  have hu : covers (native k) (publicSamples k) e Cᶜ := by
    intro c hnc
    apply covers_group _ _ hs'
    exact Finset.disjoint_left.mp hc (by simpa using hnc)
  have hh : Controlled (native k) (publicSamples k) e (fresh k) (A k) (b k) := by
    intro a u
    exact h k _ (hd k) e (fun _ ↦ a) (fun _ ↦ u) (fun _ ↦ ⟨0,by simp⟩)
  have hx (u : Bits (dimension k)) : Parity.combine u Parity.emptyBits = u := by
    funext i; simp [Parity.combine,Parity.emptyBits]
  unfold retained
  refine (Finset.abs_expect_le _ _).trans ?_
  simpa only [hx] using arbitrary _ _ e _ _ hh _ hu Parity.emptyBits

theorem circular_iff (hl : Hard r) (hd : Small A P) (hr : ∀ k, r k ≤ dimension k) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |value A r k|) := by
  obtain ⟨b,hb,h⟩ := control A hl hd hr
  have he (k : ℕ) :
      abs (advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k) -
        |value A r k|) ≤ b k := by
    rw [full]
    refine (abs_abs_sub_abs_le _ _).trans ?_
    simpa [value,moment,monomialAt] using h k Finset.univ
  constructor <;> intro hh <;> refine negligible_of_le ?_ (negligible_ofReal_add hh hb) <;>
    intro k <;> apply ENNReal.ofReal_le_ofReal <;>
    linarith [(abs_le.mp (he k)).1,(abs_le.mp (he k)).2]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random
