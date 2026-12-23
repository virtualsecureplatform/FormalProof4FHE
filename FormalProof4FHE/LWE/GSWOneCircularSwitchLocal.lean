import FormalProof4FHE.LWE.GSWOneCircularSwitchEnergy

/-! # Grouping Walsh coefficients by their restriction to selected pairs -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active.Energy.Local
open GSWSampling Restriction Prediction Extrapolate Interaction Layers.Paired
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {n k : ℕ}

def project (H : Groups n) (F : Bits n → ℝ) (a : Bits n) := F (Ball.mask H a)

theorem grouping (H : Groups n) (F : Bits n → ℝ) (z : Bits n) :
    coefficient (project H F) z =
      ∑ w ∈ Finset.univ.filter (fun w ↦ Ball.mask H w = z), coefficient F w := by
  have swap (a w : Bits n) : Parity.walsh w (Ball.mask H a) = Parity.walsh a (Ball.mask H w) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ H <;> simp [Ball.mask,hi,Bool.and_comm]
  have comm (a : Bits n) : Parity.walsh z a = Parity.walsh a z := by
    simp [Parity.walsh,Bool.and_comm]
  have he (w : Bits n) : (𝔼 a, (Parity.walsh z a:ℝ) * Parity.walsh w (Ball.mask H a)) =
      if Ball.mask H w = z then 1 else 0 := by
    simp only [swap,comm,Fintype.expect_eq_sum_div_card,SearchFiber.orthogonal,
      @eq_comm _ z (Ball.mask H w)]
    split <;> simp
  change (𝔼 a, (Parity.walsh z a : ℝ) * F (Ball.mask H a)) = _
  simp_rw [← inversion F (Ball.mask H _)]
  simp only [Finset.mul_sum,← mul_assoc,Finset.expect_sum_comm,← Finset.expect_mul,he,
    Finset.sum_filter,ite_mul,one_mul,zero_mul]

variable (D : ViewObserver k) (H : Groups ((dimension k).choose 2))

theorem project_vanish (s : Bits (dimension k)) (z : Flags (dimension k))
    (hn : ¬ owners z ⊆ ones s) : coefficient (project H (conditional D s)) z = 0 := by
  rw [grouping]
  refine Finset.sum_eq_zero fun w hw ↦ vanish D s w fun h ↦ hn ?_
  rw [← (Finset.mem_filter.mp hw).2]
  refine Finset.Subset.trans (Finset.image_mono _ ?_) h
  intro i hi
  by_cases h : i ∈ H <;> simp [Ball.diffSet,Parity.emptyBits,Ball.mask,h] at hi ⊢
  exact hi

set_option maxHeartbeats 600000 in
theorem point (z : Flags (dimension k)) :
    (2:ℝ)^(owners z).card * (coefficient (project H (typical D)) z)^2 ≤
      𝔼 s, (coefficient (project H (part D s)) z)^2 := by
  have he : coefficient (project H (typical D)) z =
      𝔼 s, mark (owners z) s * coefficient (project H (part D s)) z := by
    change coefficient (fun a ↦ 𝔼 s, part D s (Ball.mask H a)) z = _
    unfold coefficient project
    simp only [Finset.mul_expect]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    by_cases h : owners z ⊆ ones s
    · simp [mark,h]
    · have hz : coefficient (project H (part D s)) z = 0 := by
        by_cases hs : ceiling (k+1) < (ones s).card
        · simp [coefficient,project,part,hs]
        · simpa only [project,part,ite_eq_right hs,coefficient] using project_vanish D H s z h
      simp only [mark,ite_eq_right h,zero_mul]
      rw [Finset.expect_const Finset.univ_nonempty]
      exact hz
  rw [he]
  refine (mul_le_mul_of_nonneg_left (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (mark (owners z)) (fun s ↦ coefficient (project H (part D s)) z)) (by positivity)).trans_eq ?_
  rw [← mul_assoc,probability,one_mul]

noncomputable def total :=
  ∑ z, (2:ℝ)^(owners z).card * (coefficient (project H (typical D)) z)^2

theorem bound : total D H ≤ 𝔼 a, 𝔼 s, |conditional D s (Ball.mask H a)| := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun z _ ↦ point D H z).trans ?_
  rw [← Finset.expect_sum_comm,Finset.expect_comm (f := fun a s ↦ |conditional D s (Ball.mask H a)|)]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have he : (∑ z, (coefficient (project H (part D s)) z)^2) = 𝔼 a, (part D s (Ball.mask H a))^2 := by
    simp only [coefficient,Fintype.expect_eq_sum_div_card]
    exact SearchFiber.parseval _
  rw [he]
  refine Finset.expect_le_expect fun a _ ↦ ?_
  unfold part
  split
  · simp
  · rw [← sq_abs,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (bounded D s (Ball.mask H a))

def containsBlock (e : LayoutAt cubic k) : Prop :=
  ∀ i, (internalCheck e).edges i = true → i ∈ H

theorem randomized (e : LayoutAt cubic k) {b : ℝ}
    (h : Controlled (native k) (publicSamples k) e (fresh k) D b)
    (a : Flags (dimension k)) :
    (𝔼 t : Bits (cubic k), 𝔼 s, |conditional D s
      (select a (internalCheck e).edges (labels e t))|) ≤ b := by
  let g := native k
  let p := publicSamples k
  let u := whole (dimension k)
  let c := internalCheck e
  let T := translation (block e) a c.edges g p
  have he (t : Bits (cubic k)) (s : Bits (dimension k)) (w : Bits (dimension k - dimension k))
      (B : Masks (modulus k) (dimension k - dimension k) (errorCount g (dimension k) p)) :
      Switch.response (select a c.edges (labels e t)) g p u (fresh k) D Parity.emptyBits s w B =
        sensitivity g p D u (fresh k) (pad u (correction g p u w) + exterior g p u w B)
          (T (Parity.combine s (labels e t)) - correction g p u w) s := by
    have ha := Partial.exact (block e) a c.edges g p c.complete s _ (Partial.support e t)
    unfold Switch.response sensitivity
    rw [noop]
    unfold u T
    rw [← ha,affine_score, ← add_assoc, ← pad_sum, sub_add_cancel]
  unfold conditional
  apply exchange
  intro w B
  have hh (t : Bits (cubic k)) (s : Bits (dimension k)) := he t s w B
  simp only [g,p,u,c] at hh
  simp only [hh]
  exact diagonal g p e (fresh k) D h _ (fun y ↦ T y - correction g p u w)
    Parity.emptyBits

theorem estimate (e : LayoutAt cubic k) (hc : containsBlock H e) {b : ℝ}
    (h : Controlled (native k) (publicSamples k) e (fresh k) D b) : total D H ≤ b := by
  let R := fun a ↦ 𝔼 s, |conditional D s a|
  have he (t : Bits (cubic k)) : (𝔼 a, R (Ball.mask H a)) =
      𝔼 a, R (select (Ball.mask H a) (internalCheck e).edges (labels e t)) := by
    refine Fintype.expect_equiv (Parity.flipBy (cut (internalCheck e) t)) _ _ fun a ↦ ?_
    apply congrArg R
    funext i
    cases hi : (internalCheck e).edges i with
    | false => simp [Ball.mask,Parity.flipBy,Parity.combine,cut,select,hi,Parity.emptyBits]
    | true =>
      have hu := hc i hi
      simp [Ball.mask,Parity.flipBy,Parity.combine,cut,select,hi,Parity.emptyBits,hu,toggle,
        Bool.xor_left_comm,show (internalCheck e).layout = e from rfl]
  refine (bound D H).trans ?_
  change (𝔼 a, R (Ball.mask H a)) ≤ b
  rw [← Finset.expect_const (s := (Finset.univ : Finset (Bits (cubic k))))
    Finset.univ_nonempty (𝔼 a, R (Ball.mask H a))]
  refine le_trans (Finset.expect_le_expect fun t _ ↦ (he t).le) ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun a _ ↦ randomized D e h (Ball.mask H a)

theorem negligible_total {P : Polynomial ℕ} (hl : Hard cubic)
    (L : ∀ k, ViewObserver k) (hd : Small L P)
    (J : ∀ k, Groups ((dimension k).choose 2))
    (hc : ∀ k, ∃ e : LayoutAt cubic k, containsBlock (J k) e) :
    negligible (fun k ↦ ENNReal.ofReal (total (L k) (J k))) := by
  obtain ⟨ε,hε,h⟩ := uniform_menu P 1 hl
  refine negligible_of_le ?_ hε
  intro k
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨e,he⟩ := hc k
  refine estimate _ _ e he ?_
  intro a T
  exact h k _ (hd k) _ (fun _ ↦ a) (fun _ ↦ T) (fun _ ↦ ⟨0,by simp⟩)

theorem test_bound (S : Finset (Flags (dimension k))) (v : Flags (dimension k) → ℝ) :
    (∑ z ∈ S, coefficient (project H (typical D)) z * v z)^2 ≤
      total D H * ∑ z ∈ S, (v z)^2 / (2:ℝ)^(owners z).card := by
  let w := fun z : Flags (dimension k) ↦ Real.sqrt ((2:ℝ)^(owners z).card)
  have hw (z) : w z ^ 2 = (2:ℝ)^(owners z).card := Real.sq_sqrt (by positivity)
  have hp (z) : 0 < w z := by unfold w; positivity
  have he (z) : coefficient (project H (typical D)) z * v z =
      (w z * coefficient (project H (typical D)) z) * (v z / w z) := by
    have := hp z
    field_simp
  simp_rw [he]
  refine (Finset.sum_mul_sq_le_sq_mul_sq S (fun z ↦ w z * coefficient (project H (typical D)) z)
    (fun z ↦ v z / w z)).trans ?_
  simp only [mul_pow,div_pow,hw]
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ S) fun _ _ _ ↦ by positivity) (by positivity)

theorem negligible_test {P : Polynomial ℕ} (hl : Hard cubic)
    (L : ∀ k, ViewObserver k) (hd : Small L P)
    (J : ∀ k, Groups ((dimension k).choose 2))
    (hc : ∀ k, ∃ e : LayoutAt cubic k, containsBlock (J k) e)
    (S : ∀ k, Finset (Flags (dimension k))) (v : ∀ k, Flags (dimension k) → ℝ)
    (N : Polynomial ℕ)
    (hv : ∀ k, (∑ z ∈ S k, (v k z)^2 / (2:ℝ)^(owners z).card) ≤ ((N.eval k : ℕ) : ℝ)) :
    negligible (fun k ↦ ENNReal.ofReal
      ((∑ z ∈ S k, coefficient (project (J k) (typical (L k))) z * v k z)^2)) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul (negligible_total hl L hd J hc) N)
  intro k
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),mul_comm _ (total _ _)]
  exact ENNReal.ofReal_le_ofReal ((test_bound _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (hv k) (by unfold total; positivity)))

theorem split_origin (S : Finset (Flags (dimension k))) :
    typical D Parity.emptyBits -
      (∑ z ∈ Sᶜ, coefficient (project H (typical D)) z) =
      ∑ z ∈ S, coefficient (project H (typical D)) z := by
  rw [sub_eq_iff_eq_add,Finset.sum_add_sum_compl]
  have he : Ball.mask H Parity.emptyBits = Parity.emptyBits := by
    funext i
    simp [Ball.mask,Parity.emptyBits]
  simpa [project,he,Parity.walsh,Parity.bitSign,Parity.emptyBits,Ball.mask] using
      (inversion (project H (typical D)) Parity.emptyBits).symm

theorem approximation {P : Polynomial ℕ} (hl : Hard cubic)
    (L : ∀ k, ViewObserver k) (hd : Small L P)
    (J : ∀ k, Groups ((dimension k).choose 2))
    (hc : ∀ k, ∃ e : LayoutAt cubic k, containsBlock (J k) e)
    (S : ∀ k, Finset (Flags (dimension k))) (N : Polynomial ℕ)
    (hv : ∀ k, (∑ z ∈ S k, 1 / (2:ℝ)^(owners z).card) ≤ ((N.eval k : ℕ) : ℝ)) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (L k) -
        abs (∑ z ∈ (S k)ᶜ, coefficient (project (J k) (typical (L k))) z)|) := by
  have hn : negligible (fun k ↦ ENNReal.ofReal
      |∑ z ∈ S k, coefficient (project (J k) (typical (L k))) z|) := by
    apply SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _)
    simpa only [sq_abs,mul_one] using
      negligible_test hl L hd J hc S (fun _ _ ↦ 1) N (by simpa using hv)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add Active.small hn)
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [← Layers.origin_sum,origin_value]
  apply ENNReal.ofReal_le_ofReal
  refine (abs_abs_sub_abs_le _ _).trans ((abs_sub_le _ (typical (L k) Parity.emptyBits) _).trans
    (add_le_add (Active.close hk _ _) ?_))
  rw [split_origin]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active.Energy.Local
