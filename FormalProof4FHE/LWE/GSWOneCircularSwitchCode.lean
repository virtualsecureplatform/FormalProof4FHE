import FormalProof4FHE.LWE.GSWOneCircularSwitchEndpointLabels

/-! # Parity classes of the original gap under binary linear codes -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active.Energy.Mixed.Code
open GSWSampling Restriction Prediction Extrapolate Interaction Layers.Paired
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {n m d k : ℕ}

theorem large (F : Flags n → ℝ) (t : Bits n) (ht : d ≤ (ones t).card) {b : ℝ}
    (h : ∀ a : Flags n, (𝔼 u, |F (Parity.combine a
      (cut (internalCheck (Interaction.layout ht)) u))|) ≤ b) :
    (𝔼 E, |F (flags E t)|) ≤ b := by
  let a := flags Parity.emptyBits t
  let G := fun w ↦ |F (Parity.combine a w)|
  have he (E : Flags n) :
      flags E t = Parity.combine a (Ball.mask (assigned (lower n) (ones t)) E) := by
    funext u
    simp [flags,a,Parity.combine,Parity.emptyBits,Ball.mask,assigned,Oriented.owner,lower,ones]
    cases E u <;> cases t (Half.pair u).1 <;> simp
  have hb : |Owners.probe (lower n) G Parity.emptyBits (ones t)| ≤ b := by
    apply Owners.large _ _ _ _ ht
    intro w
    have ha (v : Flags n) : Parity.combine a (Parity.combine w v) =
        Parity.combine (Parity.combine a w) v := by
      funext i
      simp [Parity.combine]
    simpa only [G,abs_abs,ha] using h (Parity.combine a w)
  refine le_trans (b := Owners.probe (lower n) G Parity.emptyBits (ones t)) ?_
    ((le_abs_self _).trans hb)
  unfold Owners.probe Ball.probe
  refine Finset.expect_le_expect fun E _ ↦ ?_
  rw [he E]
  simp [G,Parity.walsh,Parity.bitSign,Parity.emptyBits]

theorem uniform (P : Polynomial ℕ) (hl : Hard cubic) :
    ∃ b : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (b k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ t : Bits (dimension k),
        cubic k ≤ (ones t).card → (𝔼 E, |edgeGap k D (flags E t)|) ≤ b k := by
  obtain ⟨b,hb,hu⟩ := Partial.uniform P hl
  refine ⟨b,hb,?_⟩
  intro k D hd t ht
  refine large _ _ ht fun a ↦ ?_
  let c := internalCheck (Interaction.layout ht)
  have he (u : Bits (cubic k)) :
      edgeGap k D (Parity.combine a (cut c u)) =
        response a c.edges (native k) (publicSamples k) c.layout (fresh k) D u := by
    simpa only [transform,inversion] using shifted k D c a u
  change (𝔼 u, |edgeGap k D (Parity.combine a (cut c u))|) ≤ _
  simp only [he]
  exact hu k _ hd c.layout a _ c.complete

structure Family (m n d : ℕ) where
  word : Bits m → Bits n
  zero : word Parity.emptyBits = Parity.emptyBits
  add : ∀ s t, word (Parity.combine s t) = Parity.combine (word s) (word t)
  weight : ∀ t, t ≠ Parity.emptyBits → d ≤ (ones (word t)).card

variable (C : Family m n d) (E : Flags n)

def agrees (z : Flags n) (x : Bits m) : Prop :=
  ∀ t, Parity.walsh z (flags E (C.word t)) = Parity.walsh x t

instance (z : Flags n) (x : Bits m) : Decidable (agrees C E z x) := by
  unfold agrees
  infer_instance

theorem orthogonal (z : Flags n) (x : Bits m) :
    (𝔼 t, (Parity.walsh x t : ℝ) * Parity.walsh z (flags E (C.word t))) =
      if agrees C E z x then 1 else 0 := by
  split
  next h =>
    have he (t : Bits m) :
        (Parity.walsh x t : ℝ) * Parity.walsh z (flags E (C.word t)) = 1 := by
      rw [h t]
      rcases Parity.unit x t with h|h <;> norm_num [h]
    simp [he]
  next h =>
    unfold agrees at h
    push Not at h
    obtain ⟨s,hs⟩ := h
    have hn : (Parity.walsh x s : ℝ) * Parity.walsh z (flags E (C.word s)) = -1 := by
      rcases Parity.unit x s with h|h <;> rcases Parity.unit z (flags E (C.word s)) with g|g <;>
        simp [h,g] at hs ⊢
    let f := fun t ↦ (Parity.walsh x t : ℝ) * Parity.walsh z (flags E (C.word t))
    have he : (𝔼 t, -f t) = 𝔼 t, f t := by
      refine Fintype.expect_equiv (Parity.flipBy s) _ _ fun t ↦ ?_
      change -f t = f (Parity.combine s t)
      simp only [f,C.add,flags_add,multiplicative]
      rw [mul_mul_mul_comm,hn,neg_one_mul]
    rw [Finset.expect_neg_distrib] at he
    change (𝔼 t, f t) = 0
    linarith

theorem grouping (F : Flags n → ℝ) (x : Bits m) :
    coefficient (fun t ↦ F (flags E (C.word t))) x =
      ∑ z ∈ Finset.univ.filter (fun z ↦ agrees C E z x), coefficient F z := by
  change (𝔼 t, (Parity.walsh x t : ℝ) * F (flags E (C.word t))) = _
  simp_rw [← inversion F (flags E _)]
  simp only [Finset.mul_sum,← mul_assoc,Finset.expect_sum_comm,← Finset.expect_mul,orthogonal C E,
    Finset.sum_filter,ite_mul,one_mul,zero_mul]

noncomputable def mass (F : Flags n → ℝ) (x : Bits m) :=
  ∑ z ∈ Finset.univ.filter (fun z ↦ agrees C E z x), coefficient F z

noncomputable def error (F : Flags n → ℝ) :=
  ∑ t ∈ Finset.univ.erase (Parity.emptyBits : Bits m), |F (flags E (C.word t))|

theorem balance (F : Flags n → ℝ) (x : Bits m) :
    |F Parity.emptyBits - (2:ℝ)^m * mass C E F x| ≤ error C E F := by
  have he : (2:ℝ)^m * mass C E F x =
      ∑ t, (Parity.walsh x t : ℝ) * F (flags E (C.word t)) := by
    rw [mass,← grouping,coefficient,Fintype.expect_eq_sum_div_card]
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    rw [mul_div_cancel₀ _ (by positivity)]
  have hz : flags E (C.word Parity.emptyBits) = Parity.emptyBits := by
    rw [C.zero]
    funext i
    simp [flags,Parity.emptyBits]
  have hw : Parity.walsh x Parity.emptyBits = 1 := by
    simp [Parity.walsh,Parity.emptyBits,Parity.bitSign]
  rw [he,← Finset.add_sum_erase _ _ (Finset.mem_univ Parity.emptyBits),hz,hw,Int.cast_one,
    one_mul,sub_add_cancel_left,abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  rcases Parity.unit x t with h|h <;> simp [h]

theorem mean_error (F : Flags n → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : Bits n, d ≤ (ones t).card → (𝔼 E, |F (flags E t)|) ≤ b) :
    (𝔼 E, error C E F) ≤ (2:ℝ)^m * b := by
  unfold error
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun t ht ↦ h _ (C.weight t (Finset.mem_erase.mp ht).1)).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ ↦ hb)).trans_eq ?_
  simp

theorem mean_bound (F : Flags n → ℝ) (x : Flags n → Bits m) :
    (𝔼 E, |abs (F Parity.emptyBits) - (2:ℝ)^m * abs (mass C E F (x E))|) ≤
      𝔼 E, error C E F := by
  refine Finset.expect_le_expect fun E _ ↦ ?_
  have hp : 0 ≤ (2:ℝ)^m := by positivity
  rw [← abs_of_nonneg hp,← abs_mul]
  exact (abs_abs_sub_abs_le _ _).trans (balance C E F _)

theorem approximation {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    {r : ℕ → ℕ} (A : ∀ k, Family (r k) (dimension k) (cubic k))
    (N : Polynomial ℕ) (hn : ∀ k, 2^(r k) ≤ N.eval k)
    (x : ∀ k, Flags (dimension k) → Bits (r k)) :
    negligible (fun k ↦ ENNReal.ofReal (𝔼 E,
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        (2:ℝ)^(r k) * abs (mass (A k) E (edgeGap k (D k)) (x k E))|)) := by
  obtain ⟨b,hb,hu⟩ := uniform P hl
  refine negligible_of_le ?_ (negligible_polynomial_mul hb N)
  intro k
  have ht : cubic k ≤ (ones (fun _ : Fin (dimension k) ↦ true)).card := by
    simpa [ones] using fits k
  have hb0 := (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans (hu k _ (hd k) _ ht)
  rw [← Layers.origin_sum,origin_value,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (mean_bound (A k) _ (x k)).trans ((mean_error (A k) _ hb0 (hu k _ (hd k))).trans ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn k) hb0

noncomputable def repeatBits (e : Fin m × Fin d ↪ Fin n) (t : Bits m) : Bits n :=
  fun i ↦ if h : ∃ w, e w = i then t h.choose.1 else false

theorem repeat_apply (e : Fin m × Fin d ↪ Fin n) (t : Bits m) (i : Fin m) (j : Fin d) :
    repeatBits e t (e (i,j)) = t i := by
  have h : ∃ w, e w = e (i,j) := ⟨_,rfl⟩
  rw [repeatBits,dite_eq_left h,e.injective h.choose_spec]

noncomputable def repetition (e : Fin m × Fin d ↪ Fin n) : Family m n d where
  word := repeatBits e
  zero := by
    funext i
    unfold repeatBits
    split <;> rfl
  add s t := by
    funext i
    simp only [repeatBits,Parity.combine]
    split <;> rfl
  weight t ht := by
    obtain ⟨i,hi⟩ : ∃ i, t i = true := by
      by_contra! h
      exact ht (funext fun i ↦ Bool.eq_false_iff.mpr (h i))
    refine le_trans (b := (Finset.univ : Finset (Fin d)).card) (by simp) ?_
    refine Finset.card_le_card_of_injOn (fun j ↦ e (i,j)) ?_ ?_
    · intro j _
      simp [ones,repeat_apply,hi]
    · intro a _ b _ h
      exact congrArg Prod.snd (e.injective h)

theorem exists_family (h : m*d ≤ n) : Nonempty (Family m n d) := by
  obtain ⟨e⟩ : Nonempty (Fin m × Fin d ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨repetition e⟩

noncomputable def weighted (F : Flags n → ℝ) (v : Bits m → ℝ) :=
  ∑ x, mass C E F x * v x

theorem dual (F : Flags n → ℝ) (v : Bits m → ℝ) :
    weighted C E F v = ∑ t, coefficient v t * F (flags E (C.word t)) := by
  have hs (s t : Bits m) : Parity.walsh s t = Parity.walsh t s := by
    simp [Parity.walsh,Bool.and_comm]
  unfold weighted mass
  simp_rw [← grouping C E F]
  simp only [coefficient,Fintype.expect_eq_sum_div_card,div_mul_eq_mul_div,← Finset.sum_div,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hs s t,mul_right_comm]

theorem weighted_bound (F : Flags n → ℝ) (v : Bits m → ℝ) (hv : coefficient v Parity.emptyBits = 1)
    {b : ℝ} (h : ∀ t : Bits n, d ≤ (ones t).card → (𝔼 E, |F (flags E t)|) ≤ b) :
    (𝔼 E, |F Parity.emptyBits - weighted C E F v|) ≤
      (∑ t ∈ Finset.univ.erase Parity.emptyBits, |coefficient v t|) * b := by
  have hz (E : Flags n) : flags E (C.word Parity.emptyBits) = Parity.emptyBits := by
    rw [C.zero]
    funext i
    simp [flags,Parity.emptyBits]
  have he (E : Flags n) : |F Parity.emptyBits - weighted C E F v| ≤
      ∑ t ∈ Finset.univ.erase Parity.emptyBits, |coefficient v t| * |F (flags E (C.word t))| := by
    rw [dual,← Finset.add_sum_erase _ _ (Finset.mem_univ Parity.emptyBits),hz,hv,one_mul,
      sub_add_cancel_left,abs_neg]
    simp_rw [← abs_mul]
    exact Finset.abs_sum_le_sum_abs _ _
  refine (Finset.expect_le_expect fun E _ ↦ he E).trans ?_
  rw [Finset.expect_sum_comm,Finset.sum_mul]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  rw [← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (h _ (C.weight t (Finset.mem_erase.mp ht).1)) (abs_nonneg _)

theorem weighted_approximation {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    {r : ℕ → ℕ} (A : ∀ k, Family (r k) (dimension k) (cubic k))
    (v : ∀ k, Bits (r k) → ℝ) (hv : ∀ k, coefficient (v k) Parity.emptyBits = 1)
    (N : Polynomial ℕ) (hn : ∀ k,
      (∑ t ∈ Finset.univ.erase Parity.emptyBits, |coefficient (v k) t|) ≤ ((N.eval k : ℕ) : ℝ)) :
    negligible (fun k ↦ ENNReal.ofReal (𝔼 E,
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        abs (weighted (A k) E (edgeGap k (D k)) (v k))|)) := by
  obtain ⟨b,hb,hu⟩ := uniform P hl
  refine negligible_of_le ?_ (negligible_polynomial_mul hb N)
  intro k
  have ht : cubic k ≤ (ones (fun _ : Fin (dimension k) ↦ true)).card := by
    simpa [ones] using fits k
  have hb0 := (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans (hu k _ (hd k) _ ht)
  rw [← Layers.origin_sum,origin_value,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (Finset.expect_le_expect fun E _ ↦ abs_abs_sub_abs_le _ _).trans ?_
  exact (weighted_bound (A k) _ _ (hv k) (hu k _ (hd k))).trans
    (mul_le_mul_of_nonneg_right (hn k) hb0)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active.Energy.Mixed.Code
