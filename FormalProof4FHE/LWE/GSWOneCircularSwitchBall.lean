import FormalProof4FHE.LWE.GSWOneCircularSwitchSpectrum
import FormalProof4FHE.LWE.GSWOneCircularReorderAccelerated

/-! # A Walsh cutoff around any center for the genuine stored-key gap -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Ball
open Restriction Prediction Interaction Extrapolate

variable {n d : ℕ}

def mask (S : Groups n) (t : Bits n) : Bits n := fun i ↦ if i ∈ S then t i else false

def diffSet (x z : Bits n) : Groups n := Finset.univ.filter fun i ↦ x i ≠ z i

noncomputable def probe (F : Bits n → ℝ) (x : Bits n) (S : Groups n) :=
  𝔼 t, (Parity.walsh x (mask S t) : ℝ) * F (mask S t)

variable (F : Bits n → ℝ) (x : Bits n)

theorem probe_empty : probe F x ∅ = F Parity.emptyBits := by
  have h (t : Bits n) : mask ∅ t = Parity.emptyBits := by funext i; simp [mask,Parity.emptyBits]
  simp [probe,h,Parity.walsh,Parity.bitSign,Parity.emptyBits]

theorem probe_bound (S : Groups n) : |probe F x S| ≤ 𝔼 t, |F (mask S t)| := by
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun t _ ↦ ?_)
  rcases Parity.unit x (mask S t) with h|h <;> simp [h]

theorem large (S : Groups n) (hs : d ≤ S.card) (b : ℝ)
    (hb : ∀ (e : Fin d ⊕ Fin (n-d) ≃ Fin n) (c : Bits (n-d)),
      (𝔼 t, |F (join e Bool (t,c))|) ≤ b) : |probe F x S| ≤ b := by
  have he (t : Bits d) (c : Bits (n-d)) :
      mask S (join (layout hs) Bool (t,c)) =
        join (layout hs) Bool (t, fun i ↦ if layout hs (.inr i) ∈ S then c i else false) := by
    funext i
    obtain ⟨v,rfl⟩ := (layout hs).surjective i
    cases v with
    | inl u =>
      have hu : layout hs (.inl u) ∈ S :=
        inside_sub hs (((Interaction.inside hs).orderIsoOfFin (inside_card hs)) u).property
      simp [mask,join,hu]
    | inr u => simp [mask,join]
  refine (probe_bound F x S).trans ?_
  rw [← Fintype.expect_equiv (join (layout hs) Bool)
    (fun z ↦ |F (mask S (join (layout hs) Bool z))|) _ (fun _ ↦ rfl),
    ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun c _ ↦ ?_
  simp only [he]
  exact hb _ _

theorem mask_eq (S : Groups n) (z : Bits n) :
    mask S x = mask S z ↔ diffSet x z ⊆ Sᶜ := by
  constructor
  · intro h i hi
    simp only [diffSet,Finset.mem_filter] at hi
    exact Finset.mem_compl.mpr fun hv ↦ hi.2 (by simpa [mask,hv] using congrFun h i)
  · intro h
    funext i
    by_cases hi : i ∈ S
    · have hz : x i = z i := by
        by_contra hn
        exact Finset.mem_compl.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)) hi
      simp [mask,hz]
    · simp [mask,hi]

theorem expansion (S : Groups n) :
    probe F x S = ∑ z, coefficient F z * monomialAt (diffSet x z) Sᶜ := by
  have swap (a t : Bits n) : Parity.walsh a (mask S t) = Parity.walsh t (mask S a) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S <;> simp [mask,hi,Bool.and_comm]
  have he (z : Bits n) : (𝔼 t, (Parity.walsh x (mask S t) : ℝ) * Parity.walsh z (mask S t)) =
      monomialAt (diffSet x z) Sᶜ := by
    simp only [swap x,swap z]
    simp only [Fintype.expect_eq_sum_div_card,SearchFiber.orthogonal,mask_eq,monomialAt]
    split <;> simp
  unfold probe
  simp_rw [← inversion F (mask S _)]
  simp only [Finset.mul_sum, ← mul_assoc, Finset.expect_sum_comm, ← Finset.expect_mul, he]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem complement_blend (U : Groups n) (r : ℝ) :
    blend (fun S ↦ monomialAt U Sᶜ) r = (1-r)^U.card := by
  rw [← monomial_blend U]
  let e : Equiv.Perm (Groups n) := ⟨fun s ↦ sᶜ, fun s ↦ sᶜ, compl_compl, compl_compl⟩
  unfold blend
  refine Fintype.sum_equiv e _ _ fun S ↦ ?_
  change massAt r S * monomialAt U Sᶜ = massAt (1-r) Sᶜ * monomialAt U Sᶜ
  have hs : S.card ≤ n := by simpa using Finset.card_le_univ S
  simp [massAt,Finset.card_compl,Nat.sub_sub_self hs,mul_comm]

theorem blend_eq (r : ℝ) :
    blend (probe F x) r = ∑ z, coefficient F z * (1-r)^(diffSet x z).card := by
  simp only [blend, expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← complement_blend (diffSet x z),blend,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

noncomputable def weightAt (t j : ℕ) := 1 - forecast t (fun r ↦ (1-r)^j)

theorem weight_zero {t j : ℕ} (h : j ≤ reach t) : weightAt t j = 0 := by
  have hp : ((1 - Polynomial.X : Polynomial ℝ)^j).natDegree ≤ reach t := by
    rw [Polynomial.natDegree_pow]
    have hd : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    simpa [Nat.mul_comm] using Nat.mul_le_mul h hd
  have he := reproduce _ hp
  simp only [Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,
    Polynomial.eval_X,sub_zero,one_pow] at he
  rw [weightAt,he,sub_self]

noncomputable def weighted (t : ℕ) :=
  ∑ z ∈ Finset.univ.filter (fun z ↦ reach t < (diffSet x z).card),
    coefficient F z * weightAt t (diffSet x z).card

theorem remainder_eq (t : ℕ) : remainder t (probe F x) = weighted F x t := by
  have ho : ∑ z, coefficient F z = F Parity.emptyBits := by
    simpa [Parity.walsh,Parity.bitSign,Parity.emptyBits] using inversion F Parity.emptyBits
  have h := breakdown t (probe F x)
  rw [probe_empty,← ho] at h
  unfold weighted
  rw [Finset.sum_subset (Finset.filter_subset _ _) (by
    intro z hz hn
    simp only [Finset.mem_filter,hz,true_and,not_lt] at hn
    rw [weight_zero hn,mul_zero])]
  simp only [weightAt,mul_sub,mul_one,Finset.sum_sub_distrib]
  rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq]
  rw [h]
  simp only [forecast,blend_eq,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem cutoff (P : Polynomial ℕ) (hl : Hard cubic) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k ≥ 1, ∀ (D : ∀ j, ViewObserver j), Within P k (D k) →
        ∀ z : Bits (dimension k),
          |profile D k Parity.emptyBits - weighted (profile D k) z (k+1)| ≤ ε k := by
  obtain ⟨b,hb,hu⟩ := Slice.uniform P hl
  have hsmall : negligible (fun k ↦ ENNReal.ofReal ((1/2)^cubic k)) := by
    refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
    intro k
    have hc : k ≤ cubic k := (Nat.le_succ k).trans (Nat.le_self_pow (by decide) _)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc)
  refine ⟨fun k ↦ ((k+1 : ℕ) : ℝ)^8 * (b k + (1/2)^cubic k),?_,?_⟩
  · refine negligible_of_le ?_ (negligible_polynomial_mul (negligible_ofReal_add hb hsmall)
      ((Polynomial.X+1)^8))
    intro k
    rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_pow]
  intro k hk D hd z
  have hp (t : Bits (dimension k)) : |profile D k t| ≤ 1 := by
    have h (X : ProbComp Bool) : Pr[= true | X].toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one
    unfold profile gap score
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (h _),
      (sub_le_self _ ENNReal.toReal_nonneg).trans (h _)⟩
  have hb0 := (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans
    (hu k _ hd (Prefix.splitAt (fits k)) (fun _ ↦ false) Parity.emptyBits)
  have h := remainder_l1 (fun _ : Unit ↦ probe (profile D k) z)
    (t := k+1) (d := cubic k) (by omega) (full_span k)
    (fun _ S ↦ (probe_bound _ _ S).trans
      (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hp _)) _ hb0 (by
        intro S hs
        exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦
          large _ _ S hs _ fun e c ↦ hu k _ hd e (fun _ ↦ false) c)
  simpa only [probe_empty,remainder_eq,Finset.expect_const,Finset.univ_nonempty] using h

theorem approximation {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) (z : ∀ k, Bits (dimension k)) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        abs (weighted (profile D k) (z k) (k+1))|) := by
  obtain ⟨ε,hε,h⟩ := cutoff P hl
  refine negligible_of_eventuallyLE ?_ hε
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [← origin]
  exact ENNReal.ofReal_le_ofReal ((abs_abs_sub_abs_le _ _).trans (h k hk D (hd k) (z k)))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Ball
