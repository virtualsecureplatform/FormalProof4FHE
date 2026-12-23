import FormalProof4FHE.LWE.GSWOneCircularDirectStar
import FormalProof4FHE.LWE.GSWOneCircularMaskCellOverlap
import FormalProof4FHE.LWE.GSWOneCircularPairSplit

/-! # Shared guesses at all levels of the fresh stored GSW key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.StoredOverlap
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Orbit
open MaskCell.Block.TableGame.Shared.Edges.Density.Balance
open Overlap

variable {q n d : ℕ} [NeZero q]
local notation "Edge" => Triangle.Index d

def errors (s y : Bits d) : Pivots q d := fun u ↦
  if y (Half.pair u).1 ≠ s (Half.pair u).1 ∧ y (Half.pair u).2 ≠ s (Half.pair u).2
  then Corner.sign (Corner.input s u) else 0

omit [NeZero q] in
theorem protected_pair (s y : Bits d) (S : Finset (Fin d)) (h : Overlap.weight s S y ≠ 0)
    (u : Edge) (hu : (Half.pair u).1 ∈ S ∨ (Half.pair u).2 ∈ S) :
    errors (q := q) s y u = 0 := by
  rcases hu with hi|hi <;> simp [errors,Overlap.support s y S h _ hi]

omit [NeZero q] in
theorem align (s y : Bits d) :
    Corner.deviation (Corner.quarter q d) s (Corner.shuffle s (Corner.input y)) =
      errors s y := by
  funext u
  rw [Corner.quarter_error]
  simp only [Corner.shuffle,Equiv.coe_fn_mk,Corner.move,Corner.input,errors,Prod.mk.injEq]
  simp
  congr 1
  exact propext (and_congr (not_congr eq_comm) (not_congr eq_comm))

variable (g : GSWGadget.Parameters q) (p : ℕ)
  (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "M" => errorCount g n p
local notation "Q" => Restriction.internal e g p

def plan (y : Bits d) : BatchTranscript (ZMod q) d M :=
  (Corner.offset (Corner.quarter q d) e g p (Corner.input y),
    Orbit.spread e g p (Corner.base (Corner.quarter q d) (Corner.input y)))

theorem exact_phase (s y : Bits d) :
    phase g p (plan g p e y) s = Q s + Orbit.spread e g p (errors s y) := by
  have h := Corner.translated (Corner.quarter q d) e g p Corner.quarter_valid s (Corner.input y)
  rw [align] at h
  unfold phase plan
  simp only [← h]
  abel

variable (χ : ProbComp (ZMod q)) (D : Observer g n p)

noncomputable def response (v : Bits (n-d)) (X : Masks q (n-d) M) (s y : Bits d) :=
  score (Twin.fixed χ M s)
    (onHalf g p D e (pad e (0,Q s + Orbit.spread e g p (errors s y)) + exterior g p e v X)) -
  score (Twin.fixed χ M s)
    (onHalf g p D e (pad e (correction g p e v) + exterior g p e v X))

theorem shift (v : Bits (n-d)) (X : Masks q (n-d) M) (s y : Bits d) :
    response g p e χ D v X s y =
      sensitivity g p D e χ (pad e (correction g p e v) + exterior g p e v X)
        (plan g p e y - correction g p e v) s := by
  unfold response sensitivity
  rw [← exact_phase, affine_score, ← add_assoc, ← pad_sum, sub_add_cancel]

theorem origin :
    advantage g n p χ D = |𝔼 v, 𝔼 X, 𝔼 s, response g p e χ D v X s s| := by
  have hz (s : Bits d) : errors (q := q) s s = 0 := by funext u; simp [errors]
  rw [genuine g p D e χ, gapAt, disintegrate, zero_average g p D e χ]
  simp only [response,hz,Orbit.spread_zero,add_zero,Finset.expect_sub_distrib,affine_score]
  congr 1; congr 1 <;> rw [Finset.expect_comm] <;>
    exact Finset.expect_congr rfl (fun _ _ ↦ by rw [Finset.expect_comm])

theorem norm_eq (s : Bits d) (μ : Law d) :
    (𝔼 y, (mix s μ y)^2) = Overlap.cost μ := by
  rw [← norm s]
  simp [Fintype.expect_eq_sum_div_card,avg,Bits]

theorem pooled (v : Bits (n-d)) (X : Masks q (n-d) M) (μ : Bits d → Law d) (B ε : ℝ)
    (hp : 0 ≤ B) (hc : ∀ s, Overlap.cost (μ s) ≤ B)
    (h : ∀ y, (𝔼 s, (response g p e χ D v X s y)^2) ≤ ε) :
    (𝔼 s, 𝔼 y, |mix s (μ s) y * response g p e χ D v X s y|) ≤ Real.sqrt (B * ε) := by
  apply Real.le_sqrt_of_sq_le
  refine (mean_square _).trans ?_
  calc
    _ ≤ 𝔼 s, B * 𝔼 y, (response g p e χ D v X s y)^2 := by
      refine Finset.expect_le_expect fun s _ ↦ ?_
      have ht := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
        (fun y ↦ |mix s (μ s) y|) (fun y ↦ |response g p e χ D v X s y|)
      simp only [← abs_mul,sq_abs,norm_eq] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right (hc s)
        (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _))
    _ ≤ _ := by
      rw [← Finset.mul_expect,Finset.expect_comm]
      exact mul_le_mul_of_nonneg_left (Finset.expect_le Finset.univ_nonempty fun y _ ↦ h y) hp

theorem normalized (s : Bits d) (μ : Law d) (h : ∑ S, μ S = 1) :
    (𝔼 y, mix s μ y) = 1 := by
  have he (S : Finset (Fin d)) : (𝔼 y, Overlap.weight s S y) = 1 := by
    simpa [Fintype.expect_eq_sum_div_card,avg,Bits] using Overlap.normalized s S
  unfold MaskCell.Block.TableGame.Shared.Edges.Density.Balance.Overlap.mix
  simp only [Finset.expect_sum_comm,← Finset.mul_expect,he,mul_one,h]

noncomputable def residual
    (μ : Bits (n-d) → Masks q (n-d) (errorCount g n p) → Bits d → Law d) :=
  𝔼 v, 𝔼 X, 𝔼 s, 𝔼 y, mix s (μ v X s) y *
    (response g p e χ D v X s s - response g p e χ D v X s y)

theorem compare (μ : Bits (n-d) → Masks q (n-d) (errorCount g n p) → Bits d → Law d)
    (hm : ∀ v X s, ∑ S, μ v X s S = 1) (δ : ℝ)
    (hb : ∀ v X, (𝔼 s, 𝔼 y, |mix s (μ v X s) y * response g p e χ D v X s y|) ≤ δ) :
    |advantage g n p χ D - (|residual g p e χ D μ|)| ≤ δ := by
  rw [origin g p e χ D]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  simp only [residual,mul_sub,Finset.expect_sub_distrib,← Finset.expect_mul,
    normalized _ _ (hm _ _ _),one_mul,sub_sub_cancel]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun v _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun X _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_ (hb v X))
  exact Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
variable {r : ℕ → ℕ}

theorem uniform (P N : Polynomial ℕ) (hl : Hard r) :
    ∃ η : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (η k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt r k)
        v X (μ : Bits (r k) → Law (r k)), (∀ s, Overlap.cost (μ s) ≤ ↑(N.eval k : ℕ)) →
        (𝔼 s, 𝔼 y, |mix s (μ s) y *
          response (native k) (publicSamples k) E (fresh k) D v X s y|) ≤ η k := by
  obtain ⟨ε,hε,hw⟩ := uniform_square P hl
  refine ⟨fun k ↦ Real.sqrt ((↑(N.eval k : ℕ) : ℝ) * max (ε k) 0),?_,?_⟩
  · apply SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _)
    refine negligible_of_le ?_ (negligible_polynomial_mul hε N)
    intro k
    rw [Real.sq_sqrt (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
      ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le]
  intro k D hd E v X μ hc
  refine pooled _ _ _ _ _ v X μ _ _ (Nat.cast_nonneg _) hc ?_
  intro y
  simp only [shift]
  exact (hw k D hd E _ _).trans (le_max_left _ _)

theorem layers (P : Polynomial ℕ) (hl : Hard r) :
    ∃ η : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (η k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt r k)
        (V : Bits (dimension k - r k) → Masks (modulus k) (dimension k - r k) (count k) →
          Bits (r k) → Finset (Fin (r k)))
        (t : Bits (dimension k - r k) → Masks (modulus k) (dimension k - r k) (count k) →
          Bits (r k) → ℕ), (∀ v X s, (t v X s)^2 ≤ (V v X s).card) →
        |advantage (native k) (dimension k) (publicSamples k) (fresh k) D -
          (|residual (native k) (publicSamples k) E (fresh k) D
            (fun v X s ↦ Overlap.layer (V v X s) (t v X s))|)| ≤ η k := by
  obtain ⟨η,hη,hu⟩ := uniform P 3 hl
  refine ⟨η,hη,?_⟩
  intro k D hd E V t ht
  apply compare
  · intro v X s
    exact layer_sum _ _ (by nlinarith [ht v X s])
  intro v X
  apply hu k D hd E v X
  intro s
  simpa using Overlap.small _ _ (ht v X s)

noncomputable def remaining (D : ∀ k, ViewObserver k) (E : ∀ k, LayoutAt r k) (k : ℕ) :=
  |residual (native k) (publicSamples k) (E k) (fresh k) (D k)
    (fun _ _ _ ↦ Overlap.layer Finset.univ (Nat.sqrt (r k)))|

theorem circular_iff {P : Polynomial ℕ} (hl : Hard r) (D : ∀ k, ViewObserver k)
    (hd : Small D P) (E : ∀ k, LayoutAt r k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (remaining D E k)) := by
  obtain ⟨η,hη,hu⟩ := layers P hl
  have he (k : ℕ) : |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
      remaining D E k| ≤ η k :=
    hu k (D k) (hd k) (E k) (fun _ _ _ ↦ Finset.univ) (fun _ _ _ ↦ Nat.sqrt (r k))
      (fun _ _ _ ↦ by simpa using Nat.sqrt_le' (r k))
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h hη)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (he k)).1])
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h hη)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (he k)).2])

open Interaction (Groups mean)

theorem restricted (s : Bits d) (S : Groups d) (F : Bits d → ℝ) :
    (𝔼 y, Overlap.weight s S y * F y) =
      Grid.thin (fun T ↦ F (Clique.guessAt s T)) Sᶜ := by
  have he (T : Groups d) : Overlap.weight s S (Clique.guessAt s T) =
      if T ⊆ Sᶜ then (2:ℝ)^S.card else 0 := by
    split
    next h =>
      unfold Overlap.weight
      have hb (i : Fin d) : Overlap.bit s S i (Clique.guessAt s T i) = if i ∈ S then 2 else 1 := by
        by_cases hi : i ∈ S
        · have ht : i ∉ T := fun hi' ↦ Finset.mem_compl.mp (h hi') hi
          simp [Overlap.bit,Clique.guessAt,Parity.flipBy,Parity.combine,hi,ht]
        simp [Overlap.bit,hi]
      simp_rw [hb]
      rw [← Finset.prod_filter,show Finset.univ.filter (· ∈ S) = S by ext; simp,Finset.prod_const]
    next h =>
      by_contra hn
      apply h
      intro i hi
      apply Finset.mem_compl.mpr
      intro hs
      have ht := Overlap.support s _ S hn i hs
      simp [Clique.guessAt,Parity.flipBy,Parity.combine,hi] at ht
  rw [Fintype.expect_eq_sum_div_card,← Equiv.sum_comp (Clique.guessAt s),Square.intersection]
  simp only [he,ite_mul,zero_mul,← Finset.sum_filter,← Finset.mul_sum]
  rw [show Finset.univ.filter (· ⊆ Sᶜ) = Sᶜ.powerset by ext; simp]
  have hs : S.card ≤ d := by simpa using Finset.card_le_univ S
  simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
    Finset.card_compl]
  rw [div_eq_div_iff (by positivity) (by positivity),mul_comm ((2:ℝ)^S.card),
    mul_assoc,← pow_add,Nat.add_sub_of_le hs]

theorem thinning (s : Bits d) (t : ℕ) (ht : t ≤ d) (F : Bits d → ℝ) :
    (𝔼 y, mix s (Overlap.layer Finset.univ t) y * F y) =
      mean (Grid.thin (fun T ↦ F (Clique.guessAt s T))) (d-t) := by
  rw [← Square.complement _ _ (Nat.sub_le _ _),Nat.sub_sub_self ht]
  unfold MaskCell.Block.TableGame.Shared.Edges.Density.Balance.Overlap.mix
  simp only [Finset.sum_mul,mul_assoc,Finset.expect_sum_comm,← Finset.mul_expect,restricted]
  unfold Overlap.layer mean Interaction.layer
  simp only [Finset.card_univ,Fintype.card_fin,ite_mul,zero_mul,← Finset.sum_filter]
  rw [show Finset.univ.filter (· ∈ (Finset.univ : Groups d).powersetCard t) =
    (Finset.univ : Groups d).powersetCard t by ext; simp,← Finset.mul_sum,div_eq_inv_mul]
  rfl

theorem exact_count (s : Bits d) (t : ℕ) (ht : t ≤ d) (F : Bits d → ℝ) :
    mean (fun T ↦ |F (Clique.guessAt s T)|) ((d-t)/2) ≤
      (d+1:ℝ) * 𝔼 y, |mix s (Overlap.layer Finset.univ t) y * F y| := by
  have hv : ∀ y, 0 ≤ mix s (Overlap.layer Finset.univ t) y := by
    intro y
    apply Finset.sum_nonneg
    intro S _
    apply mul_nonneg
    · unfold Overlap.layer
      split <;> positivity
    apply Finset.prod_nonneg
    intro i _
    unfold Overlap.bit
    split_ifs <;> norm_num
  simp_rw [abs_mul,abs_of_nonneg (hv _)]
  rw [thinning s t ht (fun y ↦ |F y|)]
  refine (Square.central _ (fun _ ↦ abs_nonneg _) (d-t) (Nat.sub_le _ _)).trans ?_
  apply mul_le_mul_of_nonneg_right
  · gcongr; omega
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦
    Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)

theorem window (P : Polynomial ℕ) (hl : Hard r) (hr : ∀ k, r k ≤ dimension k) :
    ∃ η : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (η k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt r k)
        v X (t : Bits (r k) → ℕ), (∀ s, (t s)^2 ≤ r k) →
        (𝔼 s, mean (fun T ↦ |response (native k) (publicSamples k) E (fresh k) D v X s
          (Clique.guessAt s T)|) ((r k - t s)/2)) ≤ η k := by
  obtain ⟨ε,hε,hu⟩ := uniform P 3 hl
  refine ⟨fun k ↦ ((r k:ℝ)+1) * max (ε k) 0,?_,?_⟩
  · let A : Polynomial ℕ := 2 * (Polynomial.X+1)^5 + 1
    refine negligible_of_le ?_ (negligible_polynomial_mul hε A)
    intro k
    have he : A.eval k = dimension k + 1 := by
      simp [A,dimension,RecursiveFeatureBootstrapParameters.dimension,
        RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]
    rw [he,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_max,ENNReal.ofReal_zero,
      max_eq_left zero_le,← ENNReal.ofReal_natCast,Nat.cast_add,Nat.cast_one]
    gcongr
    exact hr k
  intro k D hd E v X t ht
  have hc := hu k D hd E v X (fun s ↦ Overlap.layer Finset.univ (t s))
    (fun s ↦ by simpa using Overlap.small (Finset.univ : Groups (r k)) (t s) (by simpa using ht s))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc.trans (le_max_left _ _)) (by positivity))
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  exact exact_count s (t s) (by nlinarith [ht s]) _

def stopAt (d : ℕ) := (d - Nat.sqrt d) / 2

noncomputable def changes (F : Groups d → ℝ) :=
  ∑ j ∈ Finset.range (stopAt d), Square.star F j

theorem changes_eq (F : Groups d → ℝ) :
    changes F = F ∅ - mean F (stopAt d) := by
  have h : changes F = ∑ j ∈ Finset.range (stopAt d), (mean F j - mean F (j+1)) := by
    refine Finset.sum_congr rfl fun j hj ↦ Square.star_eq F j ?_
    rw [Finset.mem_range,stopAt] at hj
    omega
  rw [h,Finset.sum_range_sub']
  simp [mean,Interaction.layer]

noncomputable def early :=
  𝔼 v, 𝔼 X, 𝔼 s, changes (fun T ↦ response g p e χ D v X s (Clique.guessAt s T))

theorem approximation (δ : ℝ)
    (h : ∀ v X, (𝔼 s, mean (fun T ↦ |response g p e χ D v X s (Clique.guessAt s T)|)
        (stopAt d)) ≤ δ) :
    |advantage g n p χ D - (|early g p e χ D|)| ≤ δ := by
  have he (s : Bits d) : Clique.guessAt s ∅ = s := by
    funext i
    simp [Clique.guessAt,Parity.flipBy,Parity.combine]
  rw [origin g p e χ D]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  simp only [early,changes_eq,he,Finset.expect_sub_distrib,sub_sub_cancel]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun v _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun X _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_ (h v X))
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [mean,mean,abs_div,abs_of_nonneg (Nat.cast_nonneg (d.choose (stopAt d)) : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem circular_iff_early {P : Polynomial ℕ} (hl : Hard r) (hr : ∀ k, r k ≤ dimension k)
    (D : ∀ k, ViewObserver k) (hd : Small D P) (E : ∀ k, LayoutAt r k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal
      |early (native k) (publicSamples k) (E k) (fresh k) (D k)|) := by
  obtain ⟨η,hη,hu⟩ := window P hl hr
  have he (k : ℕ) : |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
      (|early (native k) (publicSamples k) (E k) (fresh k) (D k)|)| ≤ η k :=
    approximation _ _ _ _ _ _ (fun v X ↦
      hu k (D k) (hd k) (E k) v X (fun _ ↦ Nat.sqrt (r k)) (fun _ ↦ Nat.sqrt_le' _))
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h hη)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (he k)).1])
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h hη)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (he k)).2])

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.StoredOverlap
