import FormalProof4FHE.LWE.GSWOneCircularSwitchReindexed

/-! # Simultaneous one-bit mixed differences on a partially randomized key -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed
open Restriction Prediction Interaction

variable {n d : ℕ} (V : Bits n → Bits n → ℝ)

noncomputable def diagonal (x : Bits n) := 𝔼 r, V r (Parity.combine r x)

noncomputable def face (S : Groups n) := 𝔼 x, diagonal V (Ball.mask S x)

/-- Change the encryption bit and the signal bit separately at the same position. -/
noncomputable def square (i : Fin n) (r t : Bits n) :=
  V r t - V r (Prediction.toggle i t) - V (Prediction.toggle i r) t + V (Prediction.toggle i r) (Prediction.toggle i t)

noncomputable def change (S : Groups n) (i : Fin n) :=
  𝔼 x, 𝔼 r, square V i r (Parity.combine r (Ball.mask S x))

theorem flip (i : Fin n) (x : Bits n) :
    (𝔼 r, square V i r (Parity.combine r x)) =
      2 * (diagonal V x - diagonal V (Prediction.toggle i x)) := by
  have ha (r : Bits n) : Prediction.toggle i (Parity.combine r x) = Parity.combine r (Prediction.toggle i x) := by
    funext j
    by_cases h : j = i <;> simp [Prediction.toggle,Parity.combine,h]
  have hb (r y : Bits n) : Parity.combine (Prediction.toggle i r) y = Parity.combine r (Prediction.toggle i y) := by
    funext j
    by_cases h : j = i <;> simp [Prediction.toggle,Parity.combine,h]
  have hc (y : Bits n) : (𝔼 r, V (Prediction.toggle i r) (Parity.combine r (Prediction.toggle i y))) =
      diagonal V y := by
    refine Fintype.expect_equiv (Prediction.toggle i) _ _ fun r ↦ ?_
    rw [hb]
  have hi : Prediction.toggle i (Prediction.toggle i x) = x := (Prediction.toggle i).left_inv x
  have hd := hc (Prediction.toggle i x)
  rw [hi] at hd
  simp only [square,ha,Finset.expect_add_distrib,Finset.expect_sub_distrib,hd,hc]
  unfold diagonal
  ring

theorem insert_mean (F : Bits n → ℝ) (S : Groups n) (i : Fin n) (hi : i ∉ S) :
    2 * (𝔼 x, F (Ball.mask (insert i S) x)) =
      (𝔼 x, F (Ball.mask S x)) + (𝔼 x, F (Prediction.toggle i (Ball.mask S x))) := by
  let f := fun x ↦ F (Ball.mask (insert i S) x)
  have he : (𝔼 x, f x) = 𝔼 x, f (Prediction.toggle i x) := by
    symm
    exact Fintype.expect_equiv (Prediction.toggle i) _ _ fun _ ↦ rfl
  change 2 * (𝔼 x, f x) = _
  rw [two_mul]
  have hh (x : Bits n) : Ball.mask (insert i S) x =
      if x i then Prediction.toggle i (Ball.mask S x) else Ball.mask S x := by
    funext j
    by_cases hj : j = i <;> cases hx : x i <;> simp [Ball.mask,Prediction.toggle,hj,hi,hx]
  have ht (x : Bits n) : Ball.mask S (Prediction.toggle i x) = Ball.mask S x := by
    funext j
    by_cases hj : j = i <;> simp [Ball.mask,Prediction.toggle,hj,hi]
  have hh' (x : Bits n) : f x + f (Prediction.toggle i x) =
      F (Ball.mask S x) + F (Prediction.toggle i (Ball.mask S x)) := by
    unfold f
    rw [hh,hh,ht]
    cases hx : x i <;> simp [Prediction.toggle,hx,add_comm]
  rw [← Finset.expect_add_distrib (f := fun x ↦ F (Ball.mask S x))]
  simp_rw [← hh']
  rw [Finset.expect_add_distrib,← he]

theorem change_eq (S : Groups n) (i : Fin n) (hi : i ∉ S) :
    change V S i = 4 * (face V S - face V (insert i S)) := by
  simp only [change,flip,← Finset.mul_expect,Finset.expect_sub_distrib,face]
  linarith [insert_mean (diagonal V) S i hi]

theorem face_eq (S : Groups n) :
    face V S = Ball.probe (diagonal V) Parity.emptyBits S := by
  simp [face,Ball.probe,Parity.walsh,Parity.bitSign,Parity.emptyBits]

/-- A large diagonal forces simultaneous, consistently signed changes outside one set. -/
theorem simultaneous {b a : ℝ}
    (hs : smallOn d b (diagonal V))
    (hg : b + d * a < |diagonal V Parity.emptyBits|) :
    ∃ S : Groups n, S.card < d ∧ b + (d - (S.card : ℝ)) * a < |face V S| ∧
      ((∀ i ∉ S, 4 * a ≤ change V S i) ∨ (∀ i ∉ S, change V S i ≤ -(4 * a))) := by
  let score := fun S : Groups n ↦ |face V S| + S.card * a
  let A := Finset.univ.filter (fun S : Groups n ↦ S.card ≤ d)
  have h0 : (∅ : Groups n) ∈ A := by simp [A]
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image A score ⟨∅,h0⟩
  have hbig : b + d * a < |face V S| + S.card * a := by
    refine lt_of_lt_of_le ?_ (hmax ∅ h0)
    simpa [score,face_eq,Ball.probe_empty] using hg
  have hle := (Finset.mem_filter.mp hS).2
  have hlt : S.card < d := by
    by_contra! h
    have he := Ball.large (diagonal V) Parity.emptyBits S h b hs
    rw [← face_eq] at he
    rw [show d = S.card by omega] at hbig
    linarith
  have hdrop (i : Fin n) (hi : i ∉ S) :
      |face V (insert i S)| + a ≤ |face V S| := by
    have hm := hmax (insert i S) (by simp [A,Finset.card_insert_of_notMem hi,hlt])
    simp only [score,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at hm
    linarith
  refine ⟨S,hlt,by linarith,?_⟩
  rcases le_total 0 (face V S) with hp|hp
  · left
    intro i hi
    have hh := hdrop i hi
    rw [abs_of_nonneg hp] at hh
    rw [change_eq V S i hi]
    linarith [le_abs_self (face V (insert i S))]
  right
  intro i hi
  have hh := hdrop i hi
  rw [abs_of_nonpos hp] at hh
  rw [change_eq V S i hi]
  linarith [neg_le_abs (face V (insert i S))]

/-- The mixed statistic is insensitive to either key in isolation. -/
theorem cancel (f g : Bits n → ℝ) (S : Groups n) (i : Fin n) :
    change (fun r t ↦ V r t + f r + g t) S i = change V S i := by
  unfold change
  refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun r _ ↦ ?_
  unfold square
  ring

/-- The two witnesses can be different. A single small absolute change also suffices. -/
def balanced (d : ℕ) (a : ℝ) : Prop :=
  ∀ S : Groups n, S.card < d →
    (∃ i ∉ S, change V S i ≤ 4*a) ∧ (∃ i ∉ S, -(4*a) ≤ change V S i)

theorem bound {b a : ℝ} (hs : smallOn d b (diagonal V)) (hc : balanced V d a) :
    |diagonal V Parity.emptyBits| ≤ b + d*a := by
  by_contra! hg
  have hd : 0 < d := by
    by_contra! hz
    have he := Ball.large (diagonal V) Parity.emptyBits ∅ (by omega : d ≤ (∅ : Groups n).card) b hs
    rw [Ball.probe_empty] at he
    simp [show d = 0 by omega] at hg
    linarith
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨u,hu,hv⟩ := exists_between ((lt_div_iff₀ hp).mpr
    (show a * d < |diagonal V Parity.emptyBits| - b by linarith))
  obtain ⟨S,hs',_,hh⟩ := simultaneous V hs
    (show b + d * u < |diagonal V Parity.emptyBits| by linarith [(lt_div_iff₀ hp).mp hv])
  obtain ⟨⟨i,hi,hi'⟩,⟨j,hj,hj'⟩⟩ := hc S hs'
  rcases hh with h|h
  · linarith [h i hi]
  linarith [h j hj]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)

noncomputable def joint (k : ℕ) (r t : Bits (dimension k)) :=
  gap (native k) (publicSamples k) (wideRadius k) (retries k) (D k) r
    (-reset (native k) (publicSamples k) t)

/-- Conditional acceptance with encryption secret r and signal secret t. -/
noncomputable def accept (k : ℕ) (r t : Bits (dimension k)) :=
  complete (native k) (publicSamples k) (fresh k) (D k) r
    (-reset (native k) (publicSamples k) t + reset (native k) (publicSamples k) r)

theorem raw (k : ℕ) (S : Groups (dimension k)) (i : Fin (dimension k)) :
    change (joint D k) S i = change (accept D k) S i := by
  let z := fun r ↦ complete (native k) (publicSamples k) (fresh k) (D k) r
    (reset (native k) (publicSamples k) r)
  have he : joint D k = fun r t ↦ accept D k r t + -z r + 0 := by
    funext r t
    simp only [joint,gap,response,accept,z,fresh,sub_eq_add_neg,add_zero]
  rw [he]
  exact cancel (accept D k) (fun r ↦ -z r) (fun _ ↦ 0) S i

theorem genuine (k : ℕ) :
    advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) =
    |diagonal (joint D k) Parity.emptyBits| := by
  rw [fresh,Reindexed.original]
  rfl

theorem faces {r : ℕ → ℕ} (hl : Hard r) (hd : Small D P) :
    ∃ b : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (b k)) ∧
      ∀ k, smallOn (r k) (b k) (diagonal (joint D k)) := by
  obtain ⟨b,hb,h⟩ := uniform_menu P 1 hl
  refine ⟨b,hb,fun k ↦ ?_⟩
  have hc : ∀ e : LayoutAt r k,
      Controlled (native k) (publicSamples k) e (fresh k) (D k) (b k) := by
    intro e a u
    exact h k _ (hd k) e (fun _ ↦ a) (fun _ ↦ u) (fun _ ↦ ⟨0,by simp⟩)
  intro e c
  refine le_trans (Finset.expect_le_expect fun x _ ↦ ?_)
    (absolute_faces _ _ _ _ _ hc e c)
  exact (Finset.abs_expect_le _ _).trans (le_abs_self _)

theorem secure {r : ℕ → ℕ} (hl : Hard r) (hd : Small D P)
    (hr : ∀ k, r k ≤ dimension k) {a : ℕ → ℝ}
    (ha : negligible (fun k ↦ ENNReal.ofReal (a k)))
    (hc : ∀ᶠ k in Filter.atTop, balanced (accept D k) (r k) (a k)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  obtain ⟨b,hb,h⟩ := faces D hl hd
  have hn : negligible (fun k ↦ ENNReal.ofReal ((r k : ℝ) * a k)) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul ha Flip.Original.size)
    intro k
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,Flip.Original.size_eq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr k)) (by positivity)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hb hn)
  filter_upwards [hc] with k hk
  apply ENNReal.ofReal_le_ofReal
  rw [genuine]
  apply bound _ (h k) (a := a k)
  simpa only [balanced,raw] using hk

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed
