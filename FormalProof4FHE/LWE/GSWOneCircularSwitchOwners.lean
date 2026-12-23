import FormalProof4FHE.LWE.GSWOneCircularSwitchPaired
import FormalProof4FHE.LWE.GSWOneCircularSwitchBall

/-! # A cutoff by distinct assigned endpoints of the differing pairs -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners
open Restriction Prediction Extrapolate Interaction

variable {n d : ℕ} (o : Oriented.Plan n) (F : Flags n → ℝ) (x : Flags n)

def assigned (S : Groups n) : Groups (n.choose 2) :=
  Finset.univ.filter fun u ↦ Oriented.owner o u ∈ S

def used (z : Flags n) : Groups n := (Ball.diffSet x z).image (Oriented.owner o)

noncomputable def probe (S : Groups n) := Ball.probe F x (assigned o S)

theorem empty : probe o F x ∅ = F Parity.emptyBits := by
  simp [probe,assigned,Ball.probe_empty]

theorem internal (S : Groups n) (hs : d ≤ S.card) (t : Bits d)
    (u : Triangle.Index n) (hu : u ∉ assigned o S) :
    cut (internalCheck (Interaction.layout hs)) t u = false := by
  have he : (internalCheck (Interaction.layout hs)).edges u = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨hi,hj⟩ := Bool.and_eq_true _ _ |>.mp
      (show block (Interaction.layout hs) (Half.pair u).1 &&
        block (Interaction.layout hs) (Half.pair u).2 = true from h)
    apply hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    unfold Oriented.owner
    split
    · exact Layers.Paired.in_part hs _ hi
    · exact Layers.Paired.in_part hs _ hj
  simp [cut,select,he,Parity.emptyBits]

theorem large (S : Groups n) (hs : d ≤ S.card) {b : ℝ}
    (h : ∀ a : Flags n, (𝔼 t, |F (Parity.combine a
      (cut (internalCheck (Interaction.layout hs)) t))|) ≤ b) : |probe o F x S| ≤ b := by
  let C := internalCheck (Interaction.layout hs)
  have he (t : Bits d) : (𝔼 a, |F (Ball.mask (assigned o S) a)|) =
      𝔼 a, |F (Parity.combine (Ball.mask (assigned o S) a) (cut C t))| := by
    refine Fintype.expect_equiv (Parity.flipBy (cut C t)) _ _ fun a ↦ ?_
    congr 2
    funext u
    by_cases hu : u ∈ assigned o S
    · simp [Ball.mask,Parity.flipBy,Parity.combine,hu]
      cases a u <;> cases cut C t u <;> rfl
    · have hz : cut C t u = false := internal o S hs t u hu
      simp [Ball.mask,Parity.combine,hu,hz]
  refine (Ball.probe_bound _ _ _).trans ?_
  rw [← Finset.expect_const (s := (Finset.univ : Finset (Bits d))) Finset.univ_nonempty
    (𝔼 a, |F (Ball.mask (assigned o S) a)|)]
  refine le_trans (Finset.expect_le_expect fun t _ ↦ (he t).le) ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun a _ ↦ h _

theorem expansion (S : Groups n) :
    probe o F x S = ∑ z, coefficient F z * monomialAt (used o x z) Sᶜ := by
  rw [probe,Ball.expansion]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have h : Ball.diffSet x z ⊆ (assigned o S)ᶜ ↔ used o x z ⊆ Sᶜ := by
    simp [assigned,used,Finset.subset_iff]
  simp only [monomialAt,h]

theorem blend_eq (r : ℝ) :
    blend (probe o F x) r = ∑ z, coefficient F z * (1-r)^(used o x z).card := by
  simp only [blend, expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Ball.complement_blend (used o x z),blend,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

noncomputable def weighted (t : ℕ) :=
  ∑ z ∈ Finset.univ.filter (fun z ↦ reach t < (used o x z).card),
    coefficient F z * Ball.weightAt t (used o x z).card

theorem remainder_eq (t : ℕ) : remainder t (probe o F x) = weighted o F x t := by
  have ho : ∑ z, coefficient F z = F Parity.emptyBits := by
    simpa [Parity.walsh,Parity.bitSign,Parity.emptyBits] using inversion F Parity.emptyBits
  have h := breakdown t (probe o F x)
  rw [empty,← ho] at h
  unfold weighted
  rw [Finset.sum_subset (Finset.filter_subset _ _) (by
    intro z hz hn
    simp only [Finset.mem_filter,hz,true_and,not_lt] at hn
    rw [Ball.weight_zero hn,mul_zero])]
  simp only [Ball.weightAt,mul_sub,mul_one,Finset.sum_sub_distrib]
  rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq]
  rw [h]
  simp only [forecast,blend_eq,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem cutoff_at (P : Polynomial ℕ) (hl : Hard cubic) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k ≥ 1, ∀ (D : ViewObserver k), Within P k D →
        ∀ (o : Oriented.Plan (dimension k)) (z w : Flags (dimension k)),
          |edgeGap k D w - weighted o (fun a ↦ edgeGap k D (Parity.combine w a)) z (k+1)| ≤ ε k := by
  obtain ⟨b,hb,hu⟩ := Partial.uniform P hl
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
  intro k hk D hd o z w
  have hp (t : Flags (dimension k)) : |edgeGap k D t| ≤ 1 := by
    have h (X : ProbComp Bool) : Pr[= true | X].toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one
    unfold edgeGap score
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (h _),
      (sub_le_self _ ENNReal.toReal_nonneg).trans (h _)⟩
  let C := internalCheck (Prefix.splitAt (fits k))
  have hb0 := (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans
    (hu k _ hd C.layout Parity.emptyBits C.edges C.complete)
  have h := remainder_l1 (fun _ : Unit ↦ probe o (fun a ↦ edgeGap k D (Parity.combine w a)) z)
    (t := k+1) (d := cubic k) (by omega) (full_span k)
    (fun _ S ↦ (Ball.probe_bound _ _ (assigned o S)).trans
      (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hp _)) _ hb0 (by
        intro S hs
        refine Finset.expect_le Finset.univ_nonempty fun _ _ ↦ large o _ z S hs fun a ↦ ?_
        let c := internalCheck (Interaction.layout hs)
        let v := Parity.combine w a
        have he (t : Bits (cubic k)) :
            edgeGap k D (Parity.combine v (cut c t)) =
              response v c.edges (native k) (publicSamples k) c.layout (fresh k) D t := by
          simpa only [transform,inversion] using shifted k D c v t
        have ha (y : Flags (dimension k)) : Parity.combine w (Parity.combine a y) =
            Parity.combine v y := by funext i; simp [v,Parity.combine]
        change (𝔼 t, |edgeGap k D (Parity.combine w (Parity.combine a (cut c t)))|) ≤ _
        simp only [ha,he]
        exact hu k _ hd c.layout v _ c.complete)
  have hz : Parity.combine w Parity.emptyBits = w := by funext i; simp [Parity.combine,Parity.emptyBits]
  simpa only [hz,empty,remainder_eq,Finset.expect_const,Finset.univ_nonempty] using h

theorem cutoff (P : Polynomial ℕ) (hl : Hard cubic) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k ≥ 1, ∀ (D : ViewObserver k), Within P k D →
        ∀ (o : Oriented.Plan (dimension k)) (z : Flags (dimension k)),
          |edgeGap k D Parity.emptyBits - weighted o (edgeGap k D) z (k+1)| ≤ ε k := by
  obtain ⟨ε,hε,h⟩ := cutoff_at P hl
  refine ⟨ε,hε,?_⟩
  intro k hk D hd o z
  have he (a : Flags (dimension k)) : Parity.combine Parity.emptyBits a = a := by
    funext i
    simp [Parity.combine,Parity.emptyBits]
  simpa only [he] using h k hk D hd o z Parity.emptyBits

theorem approximation {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) (o : ∀ k, Oriented.Plan (dimension k))
    (z : ∀ k, Flags (dimension k)) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        abs (weighted (o k) (edgeGap k (D k)) (z k) (k+1))|) := by
  obtain ⟨ε,hε,h⟩ := cutoff P hl
  refine negligible_of_eventuallyLE ?_ hε
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [← Layers.origin_sum,Layers.Paired.origin_value]
  exact ENNReal.ofReal_le_ofReal ((abs_abs_sub_abs_le _ _).trans (h k hk _ (hd k) (o k) (z k)))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners
