import FormalProof4FHE.LWE.GSWOneCircularSwitchLocal
import FormalProof4FHE.LWE.GSWOneCircularSwitchMany

/-! # Using one or both endpoint labels independently on each pair -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active.Energy.Mixed
open GSWSelfKey GSWSampling Restriction Prediction Extrapolate Interaction Layers.Paired
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {n k : ℕ}

def flags (E : Flags n) (t : Bits n) : Flags n := fun u ↦
  xor (E u && t (Half.pair u).1) (t (Half.pair u).2)

def adjust (E : Flags n) (y : Bits n) : Flags n := fun u ↦
  if E u then false else !(y (Half.pair u).1)

theorem affine {q : ℕ} (E : Flags n) (s t : Bits n) :
    products (q := q) (flags E t) s =
      products (toggle (adjust E (Parity.combine s t)) t) s := by
  funext u
  cases he : E u <;> cases hs : s (Half.pair u).1 <;> cases ht : t (Half.pair u).1 <;>
    simp [products,flags,toggle,adjust,Parity.combine,binaryEmbed,he,hs,ht]

variable (D : ViewObserver k) (E : Flags (dimension k))

theorem randomized (e : LayoutAt cubic k) {b : ℝ}
    (h : Controlled (native k) (publicSamples k) e (fresh k) D b)
    (c : Bits (dimension k - cubic k)) :
    (𝔼 t : Bits (cubic k), 𝔼 s, |conditional D s
      (flags E (join e Bool (t,c)))|) ≤ b := by
  let g := native k
  let p := publicSamples k
  let u := whole (dimension k)
  let T := fun y ↦ plan (adjust E y) g p u y
  have he (t : Bits (cubic k)) (s : Bits (dimension k)) (w : Bits (dimension k - dimension k))
      (B : Masks (modulus k) (dimension k - dimension k) (errorCount g (dimension k) p)) :
      Switch.response (flags E (join e Bool (t,c))) g p u (fresh k) D Parity.emptyBits s w B =
        sensitivity g p D u (fresh k) (pad u (correction g p u w) + exterior g p u w B)
          (T (Parity.combine s (join e Bool (t,c))) - correction g p u w) s := by
    unfold T
    rw [← Switch.shift]
    have hi (v : Bits (dimension k)) : Parity.combine s (Parity.combine s v) = v := by
      funext i
      simp [Parity.combine]
    simp only [hi,Switch.response,noop,gamePhase,affine]
  unfold conditional
  apply exchange
  intro w B
  have hh (t : Bits (cubic k)) (s : Bits (dimension k)) := he t s w B
  simp only [g,p,u] at hh
  simp only [hh]
  exact diagonal g p e (fresh k) D h _ (fun y ↦ T y - correction g p u w)
    c

noncomputable def profile (t : Bits (dimension k)) := typical D (flags E t)

theorem bounded_profile (t : Bits (dimension k)) :
    |profile D E t| ≤ 𝔼 s, |conditional D s (flags E t)| := by
  unfold profile typical
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  split <;> simp

theorem uniform (P : Polynomial ℕ) (hl : Hard cubic) :
    ∃ b : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (b k)) ∧
      ∀ k (L : ViewObserver k), Within P k L → ∀ (E : Flags (dimension k))
        (e : LayoutAt cubic k) (c : Bits (dimension k - cubic k)),
        (𝔼 t, |profile L E (join e Bool (t,c))|) ≤ b k := by
  obtain ⟨b,hb,h⟩ := uniform_menu P 1 hl
  refine ⟨b,hb,?_⟩
  intro k L hd E e c
  refine (Finset.expect_le_expect fun t _ ↦ bounded_profile L E _).trans
    (randomized L E e ?_ c)
  intro a T
  exact h k _ hd e (fun _ ↦ a) (fun _ ↦ T) (fun _ ↦ ⟨0,by simp⟩)

theorem flags_add (E : Flags n) (s t : Bits n) :
    flags E (Parity.combine s t) = Parity.combine (flags E s) (flags E t) := by
  funext u
  cases he : E u <;> simp [flags,Parity.combine,he,Bool.xor_left_comm]

def matchesLabels (E z : Flags n) (x : Bits n) : Prop :=
  ∀ t, Parity.walsh z (flags E t) = Parity.walsh x t

instance (E z : Flags n) (x : Bits n) : Decidable (matchesLabels E z x) := by
  unfold matchesLabels
  infer_instance

theorem orthogonal (E z : Flags n) (x : Bits n) :
    (𝔼 t, (Parity.walsh x t : ℝ) * Parity.walsh z (flags E t)) =
      if matchesLabels E z x then 1 else 0 := by
  split
  next h =>
    have he (t : Bits n) :
        (Parity.walsh x t : ℝ) * Parity.walsh z (flags E t) = 1 := by
      rw [h t]
      rcases Parity.unit x t with h|h <;> norm_num [h]
    simp [he]
  next h =>
    unfold matchesLabels at h
    push Not at h
    obtain ⟨s,hs⟩ := h
    have hn : (Parity.walsh x s : ℝ) * Parity.walsh z (flags E s) = -1 := by
      rcases Parity.unit x s with h|h <;> rcases Parity.unit z (flags E s) with g|g <;>
        simp [h,g] at hs ⊢
    let f := fun t ↦ (Parity.walsh x t : ℝ) * Parity.walsh z (flags E t)
    have he : (𝔼 t, -f t) = 𝔼 t, f t := by
      refine Fintype.expect_equiv (Parity.flipBy s) _ _ fun t ↦ ?_
      change -f t = f (Parity.combine s t)
      simp only [f,flags_add,multiplicative]
      rw [mul_mul_mul_comm,hn,neg_one_mul]
    rw [Finset.expect_neg_distrib] at he
    change (𝔼 t, f t) = 0
    linarith

theorem grouping (E : Flags n) (F : Flags n → ℝ) (x : Bits n) :
    coefficient (fun t ↦ F (flags E t)) x =
      ∑ z ∈ Finset.univ.filter (fun z ↦ matchesLabels E z x), coefficient F z := by
  change (𝔼 t, (Parity.walsh x t : ℝ) * F (flags E t)) = _
  simp_rw [← inversion F (flags E _)]
  simp only [Finset.mul_sum,← mul_assoc,Finset.expect_sum_comm,← Finset.expect_mul,orthogonal,
    Finset.sum_filter,ite_mul,one_mul,zero_mul]

theorem shifted_coefficient (F : Flags n → ℝ) (a z : Flags n) :
    coefficient (fun w ↦ F (Parity.combine a w)) z =
      (Parity.walsh z a : ℝ) * coefficient F z := by
  unfold coefficient
  rw [Finset.mul_expect]
  refine Fintype.expect_equiv (Parity.flipBy a) _ _ fun w ↦ ?_
  change _ = (Parity.walsh z a : ℝ) *
    ((Parity.walsh z (Parity.combine a w) : ℝ) * F (Parity.combine a w))
  rw [multiplicative]
  rcases Parity.unit z a with h|h <;> simp [h]

theorem average_formula (F : Flags n → ℝ) (t : Bits n) :
    (𝔼 E, F (flags E t)) =
      ∑ z, (Parity.walsh z (flags Parity.emptyBits t) : ℝ) * coefficient F z *
        monomialAt (owners z) (ones t)ᶜ := by
  let a := flags Parity.emptyBits t
  have he (E : Flags n) :
      flags E t = Parity.combine a (Ball.mask (assigned (lower n) (ones t)) E) := by
    funext u
    simp [flags,a,Parity.combine,Parity.emptyBits,Ball.mask,assigned,Oriented.owner,lower,ones]
    cases E u <;> cases t (Half.pair u).1 <;> simp
  have h := Owners.expansion (lower n) (fun w ↦ F (Parity.combine a w)) Parity.emptyBits (ones t)
  simp only [shifted_coefficient] at h
  rw [show (𝔼 E, F (flags E t)) = Owners.probe (lower n)
      (fun w ↦ F (Parity.combine a w)) Parity.emptyBits (ones t) by
    unfold Owners.probe Ball.probe
    refine Finset.expect_congr rfl fun E _ ↦ ?_
    rw [he E]
    simp [Parity.walsh,Parity.bitSign,Parity.emptyBits]]
  exact h

noncomputable def meanProfile (D : ViewObserver k)
    (choose : Flags (dimension k) → Flags (dimension k)) (t : Bits (dimension k)) :=
  𝔼 E, profile D (choose E) t

theorem mean_approximation {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (choose : ∀ k, Flags (dimension k) → Flags (dimension k))
    (ys : ∀ k, List (Bits (dimension k)))
    (m : ℕ) (hm : ∀ k, (ys k).length ≤ m) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        abs (Ball.Many.residual (k+1) (meanProfile (D k) (choose k)) (ys k))|) := by
  obtain ⟨b,hb,hu⟩ := uniform P hl
  have hsmall : negligible (fun k ↦ ENNReal.ofReal ((1/2)^cubic k)) := by
    refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
    intro k
    have hc : k ≤ cubic k := (Nat.le_succ k).trans (Nat.le_self_pow (by decide) _)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc)
  refine negligible_of_eventuallyLE ?_ (negligible_add Active.small (negligible_polynomial_mul
    (negligible_ofReal_add hb hsmall) ((1+(Polynomial.X+1)^8)^m)))
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hp (u : Bits (dimension k)) : |meanProfile (D k) (choose k) u| ≤ 1 := by
    unfold meanProfile
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ ?_)
    exact (bounded_profile _ _ _).trans
      (Finset.expect_le Finset.univ_nonempty fun s _ ↦ bounded _ _ _)
  have hb0 := (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans
    (hu k _ (hd k) Parity.emptyBits (Prefix.splitAt (fits k)) Parity.emptyBits)
  have he := Ball.Many.reduction (t := k+1) (d := cubic k) (by omega) (full_span k)
    hb0 (meanProfile (D k) (choose k)) hp (by
      intro e c
      unfold meanProfile
      refine le_trans (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _) ?_
      rw [Finset.expect_comm]
      exact Finset.expect_le Finset.univ_nonempty fun E _ ↦ hu k _ (hd k) (choose k E) e c) (ys k)
  rw [← Layers.origin_sum,origin_value]
  refine (ENNReal.ofReal_le_ofReal ((abs_sub_le _ |meanProfile (D k) (choose k) Parity.emptyBits| _).trans
    (add_le_add ((abs_abs_sub_abs_le _ _).trans (show _ ≤ budget k from ?_)) le_rfl))).trans ?_
  · have hz (E : Flags (dimension k)) : flags E Parity.emptyBits = Parity.emptyBits := by
      funext i
      simp [flags,Parity.emptyBits]
    simp only [meanProfile,profile,hz,Finset.expect_const,Finset.univ_nonempty]
    exact Active.close hk _ _
  refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
  dsimp only
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine ((abs_abs_sub_abs_le _ _).trans he).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  exact (sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ (by simp; positivity) (hm k))

theorem approximation {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (E : ∀ k, Flags (dimension k)) (ys : ∀ k, List (Bits (dimension k)))
    (m : ℕ) (hm : ∀ k, (ys k).length ≤ m) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        abs (Ball.Many.residual (k+1) (profile (D k) (E k)) (ys k))|) := by
  have he (k : ℕ) : meanProfile (D k) (fun _ ↦ E k) = profile (D k) (E k) := by
    funext t
    exact Finset.expect_const Finset.univ_nonempty _
  have h := mean_approximation hl D hd (fun k _ ↦ E k) ys m hm
  simp_rw [he] at h
  exact h

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active.Energy.Mixed
