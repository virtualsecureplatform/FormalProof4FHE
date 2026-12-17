import FormalProof4FHE.LWE.GSWOneCircularSwitchGraph

/-! # Point evaluation and the uniform partial-cut estimates -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Point
open Restriction Prediction Extrapolate

variable {n d : ℕ}

theorem equal_pair (C : Check n d) (s t : Bits d) (h : cut C s = cut C t)
    (i j : Fin d) : xor (s i) (s j) = xor (t i) (t j) := by
  have forward (a b : Fin d) (hab : C.layout (.inl a) < C.layout (.inl b)) :
      xor (s a) (s b) = xor (t a) (t b) := by
    let u := Triangle.rank _ _ hab
    have he : C.edges u = true := C.complete u
      (by simp [u,Half.pair_rank,block]) (by simp [u,Half.pair_rank,block])
    have hx := congrFun h u
    simp only [cut,select,he,↓reduceIte,toggle,Parity.emptyBits,Bool.false_xor] at hx
    simpa [u,Half.pair_rank,labels,join] using hx
  rcases lt_trichotomy (C.layout (.inl i)) (C.layout (.inl j)) with hlt|he|hgt
  · exact forward i j hlt
  · have hij := Sum.inl.inj (C.layout.injective he)
    simp [hij]
  · simpa only [Bool.xor_comm (s j),Bool.xor_comm (t j)] using forward j i hgt

def complement (t : Bits d) : Bits d := fun i ↦ !(t i)

theorem fiber (C : Check n d) (s t : Bits d) (h : cut C s = cut C t) :
    s = t ∨ s = complement t := by
  by_cases he : s = t
  · exact Or.inl he
  right
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  funext j
  have hp := equal_pair C s t h i j
  unfold complement
  revert hp hi
  cases s i <;> cases t i <;> cases s j <;> cases t j <;> decide

noncomputable def atom (a : Flags n) : ℝ := by
  classical
  exact if a = Parity.emptyBits then 1 else 0

theorem concentration (C : Check n d) (a : Flags n) :
    (𝔼 t, |atom (Parity.combine a (cut C t))|) ≤ 2 / (2:ℝ)^d := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases he : ∃ t, Parity.combine a (cut C t) = Parity.emptyBits
  · obtain ⟨t,ht⟩ := he
    calc
      _ ≤ ∑ s : Bits d, ((if s = t then (1:ℝ) else 0) +
          (if s = complement t then 1 else 0)) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        unfold atom
        split
        next hs =>
          have hh : cut C s = cut C t := by
            funext u
            have hu := congrFun (hs.trans ht.symm) u
            simpa [Parity.combine] using hu
          rcases fiber C s t hh with h|h <;> simp [h] <;> split <;> norm_num
        next => simp only [abs_zero]; split <;> split <;> norm_num
      _ = 2 := by simp [Finset.sum_add_distrib]; norm_num
  · push Not at he
    simp [atom,he]

/-- The largest mean absolute response over all shifted partial cuts. -/
noncomputable def peak (d : ℕ) (f : Flags n → ℝ) : ℝ :=
  sSup (insert 0 (Set.range fun p : Check n d × Flags n ↦
    𝔼 t, |f (Parity.combine p.2 (cut p.1 t))|))

theorem peak_le (f : Flags n → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (C : Check n d) (a : Flags n), (𝔼 t, |f (Parity.combine a (cut C t))|) ≤ b) :
    peak d f ≤ b := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro x (rfl|⟨⟨C,a⟩,rfl⟩)
  · exact hb
  · exact h C a

theorem price {B δ : ℝ} (hb : 0 ≤ B)
    (h : ∀ f : Flags n → ℝ, (∀ a, f a ∈ Set.Icc (0:ℝ) 1) →
      |f Parity.emptyBits| ≤ B * peak d f + δ) :
    (1 - δ) * 2^d ≤ 2 * B := by
  have hp : peak d (atom (n := n)) ≤ 2 / (2:ℝ)^d :=
    peak_le _ (by positivity) concentration
  have ha := h atom (by intro a; unfold atom; split <;> simp)
  have hz : atom (n := n) Parity.emptyBits = 1 := by simp [atom]
  rw [hz,abs_one] at ha
  have hu := ha.trans (add_le_add (mul_le_mul_of_nonneg_left hp hb) (le_refl δ))
  rw [← mul_div_assoc, mul_comm B] at hu
  exact (le_div_iff₀ (by positivity : (0:ℝ) < 2^d)).mp (by linarith)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem uniform_peak {r : ℕ → ℕ} {P : Polynomial ℕ} (hl : Hard r)
    (D : ∀ k, ViewObserver k) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal (peak (r k) (edgeGap k (D k)))) := by
  obtain ⟨b,hb,h⟩ := Partial.uniform P hl
  refine negligible_of_le ?_ hb
  intro k
  have hz : ENNReal.ofReal (b k) = ENNReal.ofReal (max (b k) 0) := by
    rcases le_total (b k) 0 with hle|hle
    · rw [max_eq_right hle, ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_zero]
    · rw [max_eq_left hle]
  rw [hz]
  apply ENNReal.ofReal_le_ofReal
  apply peak_le _ (le_max_right _ _)
  intro C a
  refine le_trans ?_ (le_max_left _ _)
  have he (t : Bits (r k)) : edgeGap k (D k) (Parity.combine a (cut C t)) =
      response a C.edges (native k) (publicSamples k) C.layout (fresh k) (D k) t :=
    (inversion _ _).symm.trans (shifted k (D k) C a t)
  simp only [he]
  exact h k _ (hd k) C.layout a C.edges C.complete

theorem recover (C : Check n d) (f : Flags n → ℝ) (a : Flags n) :
    |f a| ≤ (2:ℝ)^d * peak d f := by
  classical
  let F := fun p : Check n d × Flags n ↦
    𝔼 t, |f (Parity.combine p.2 (cut p.1 t))|
  have hb : BddAbove (insert 0 (Set.range F)) := by
    obtain ⟨b,hb⟩ := (Set.finite_range fun x ↦ |f x|).bddAbove
    refine ⟨max 0 b,?_⟩
    rintro x (rfl|⟨p,rfl⟩)
    · exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      unfold F
      refine le_trans ?_ (Finset.expect_const (s := (Finset.univ : Finset (Bits d))) Finset.univ_nonempty b).le
      exact Finset.expect_le_expect fun t _ ↦ hb ⟨_,rfl⟩
  have hl : F (C,a) ≤ peak d f :=
    le_csSup hb (Set.mem_insert_of_mem _ (Set.mem_range_self (C,a)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
  have hz : Parity.combine a (cut C Parity.emptyBits) = a := by
    have he : labels C.layout Parity.emptyBits = Parity.emptyBits := by
      funext i
      obtain ⟨v,rfl⟩ := C.layout.surjective i
      cases v <;> simp [labels,join,Parity.emptyBits]
    funext u
    simp [cut,he,select,toggle,Parity.emptyBits,Parity.combine]
  simp only [F,Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity : (2:ℝ)^d ≠ 0)]
  simpa only [hz] using Finset.single_le_sum (f := fun t ↦ |f (Parity.combine a (cut C t))|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (Parity.emptyBits : Bits d))

theorem security {r : ℕ → ℕ} {P : Polynomial ℕ} (hl : Hard r)
    (D : ∀ k, ViewObserver k) (hd : Small D P) (N : Polynomial ℕ)
    {δ : ℕ → ℝ} (hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (h : ∀ᶠ k in Filter.atTop, |edgeGap k (D k) Parity.emptyBits| ≤
      ((N.eval k : ℕ) : ℝ) * peak (r k) (edgeGap k (D k)) + δ k) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  have hp := negligible_polynomial_mul (uniform_peak hl D hd) N
  have hm : negligible (fun k ↦ ENNReal.ofReal
      (((N.eval k : ℕ) : ℝ) * peak (r k) (edgeGap k (D k)))) := by
    refine negligible_of_le ?_ hp
    intro k
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hm hδ)
  filter_upwards [h] with k hk
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ hk
  unfold edgeGap Parity.emptyBits
  rw [show publicMap (native k) (publicSamples k) (whole (dimension k)) (fun _ ↦ false) = id
    from funext (Switch.identity _ _ _),Function.comp_id]
  exact le_rfl

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Point
