import FormalProof4FHE.LWE.GSWOneCircularReorderFaithful
import FormalProof4FHE.LWE.GSWOneCircularSwitchPublic

/-! # An LWE bound for a public random cut on genuine stored keys -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Orbit GSWQuadraticPreimageGSW
  GSWStoredSecurityView GSWMixedStoredView

variable {q n d : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Key" => StoredView g n p

theorem update_twice (a b : Flags d) (X : Raw) :
    update g p e a (update g p e b X) = update g p e (fun u ↦ xor (a u) (b u)) X := by
  apply Prod.ext
  · ext i j
    cases h : tag g p e j with
    | none => simp [update,desc,h,Flip.reflect,deltaRow]
    | some x =>
      obtain ⟨u,w⟩ := x
      cases a' : a u <;> cases b' : b u <;>
        simp [update,desc,h,a',b',Flip.reflect,deltaRow]
  · funext j
    cases h : tag g p e j with
    | none => simp [update,desc,h,Flip.reflect]
    | some x =>
      obtain ⟨u,w⟩ := x
      cases a' : a u <;> cases b' : b u <;> simp [update,desc,h,a',b',Flip.reflect]

theorem compose (a b : Flags d) (X : Key) :
    publicMap g p e a (publicMap g p e b X) =
      publicMap g p e (fun u ↦ xor (a u) (b u)) X := by
  simp only [publicMap,readView_storeTranscript, update_twice]

theorem identity (X : Key) : publicMap g p e (fun _ ↦ false) X = X := by
  have he (A : Raw) : update g p e (fun _ ↦ false) A = A := by
    have hz (j : Fin M) : desc g p e (fun _ ↦ false) j = none := by
      unfold desc
      split <;> simp
    apply Prod.ext
    · ext i j; simp [update,hz,Flip.reflect,deltaRow]
    · funext j; simp [update,hz,Flip.reflect]
  simp [publicMap,he,roundtrip]

variable (a : Flags d) (D : Observer g n p) (χ : ProbComp (ZMod q))

noncomputable def deviation :=
  𝔼 t : Bits d, |score (real g n p χ) (D ∘ publicMap g p e (toggle a t)) -
    score (zero g n p χ) D|

theorem distance (R rounds : ℕ) :
    deviation g p e a D (UniformInterval.sample q R rounds) ≤
      (𝔼 t, |gapAt g p D e (UniformInterval.sample q R rounds)
        (gamePhase (toggle a t) g p e)|) + 2 * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  unfold deviation
  rw [← Finset.expect_const (s := (Finset.univ : Finset (Bits d))) Finset.univ_nonempty
    (2 * ((M:ℝ) * (1/2:ℝ)^rounds)), ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun t _ ↦ ?_
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add (transfer g p e (toggle a t) D R rounds) le_rfl)

noncomputable def change :=
  𝔼 t : Bits d, (score (real g n p χ) D -
    score (real g n p χ) (D ∘ publicMap g p e (toggle (fun _ ↦ false) t)))

theorem original_comparison :
    |advantage g n p χ D - (|change g p e D χ|)| ≤
      deviation g p e (fun _ ↦ false) D χ := by
  have he : advantage g n p χ D = |score (real g n p χ) D - score (zero g n p χ) D| := rfl
  rw [he, change, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left, deviation]
  refine le_trans ?_ (Finset.abs_expect_le _ _)
  rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem public_bound {r : ℕ → ℕ} (P : Polynomial ℕ) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (L : ViewObserver k), Within P k L → ∀ (u : LayoutAt r k) (A : Flags (r k)),
        deviation (native k) (publicSamples k) u A L (fresh k) ≤ ε k := by
  obtain ⟨ε,hε,h⟩ := Switch.uniform P hl
  have he : negligible (fun k ↦ ENNReal.ofReal (2 * ((count k:ℝ) * (1/2:ℝ)^retries k))) := by
    refine negligible_of_le ?_
      (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible (2 * rowPolynomial))
    intro k
    rw [Polynomial.eval_mul, Polynomial.eval_ofNat, rowPolynomial_eval, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul 2, Nat.cast_ofNat, mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    unfold retries scale
    nlinarith
  refine ⟨_,negligible_ofReal_add hε he,?_⟩
  intro k L hd u A
  exact (distance _ _ _ _ _ _ _).trans (add_le_add (h k L hd u A) le_rfl)

theorem approximation {r : ℕ → ℕ} {P : Polynomial ℕ} (hl : Hard r)
    (L : ∀ k, ViewObserver k) (hd : Small L P) (u : ∀ k, LayoutAt r k) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (L k) -
        (|change (native k) (publicSamples k) (u k) (L k) (fresh k)|)|) := by
  obtain ⟨ε,hε,h⟩ := public_bound P hl
  refine negligible_of_le ?_ hε
  intro k
  exact ENNReal.ofReal_le_ofReal ((original_comparison _ _ _ _ _).trans (h k _ (hd k) (u k) _))

/-- A polynomial list suffices when every public cut produces one of
the listed observer functions on the whole stored view. -/
def Cover (m : ℕ) : Prop :=
  ∃ T : Fin m → Bits d, ∀ t : Bits d, ∃ i,
    D ∘ publicMap g p e (toggle (fun _ ↦ false) t) =
      D ∘ publicMap g p e (toggle (fun _ ↦ false) (T i))

theorem covered {m : ℕ} (h : Cover g p e D m) (ε : ℝ)
    (hb : ∀ A, deviation g p e A D χ ≤ ε) :
    advantage g n p χ D ≤ m * ε := by
  obtain ⟨T,hT⟩ := h
  let C := toggle (fun _ : Triangle.Index d ↦ false)
  let f (i : Fin m) (t : Bits d) :=
    |score (real g n p χ) (D ∘ publicMap g p e (toggle (C (T i)) t)) -
      score (zero g n p χ) D|
  calc
    _ = 𝔼 _ : Bits d, advantage g n p χ D :=
      (Finset.expect_const Finset.univ_nonempty _).symm
    _ ≤ 𝔼 t, ∑ i, f i t := by
      refine Finset.expect_le_expect fun t _ ↦ ?_
      obtain ⟨i,hi⟩ := hT t
      have he : D ∘ publicMap g p e (toggle (C (T i)) t) = D := by
        funext X
        have hj := congrFun hi (publicMap g p e (C (T i)) X)
        have ht : (fun u ↦ xor (C t u) (C (T i) u)) = toggle (C (T i)) t := by
          funext u
          simp [C,toggle,Bool.xor_comm]
        change D (publicMap g p e (C t) _) = D (publicMap g p e (C (T i)) _) at hj
        rw [compose,compose,ht,show (fun u ↦ xor (C (T i) u) (C (T i) u)) =
          (fun _ ↦ false) from by funext u; simp, identity] at hj
        exact hj
      refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ f i t)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
      unfold f
      rw [he]
      exact le_rfl
    _ = ∑ i, deviation g p e (C (T i)) D χ := by rw [Finset.expect_sum_comm]; rfl
    _ ≤ ∑ _ : Fin m, ε := Finset.sum_le_sum fun _ _ ↦ hb _
    _ = _ := by simp [nsmul_eq_mul]

theorem secure_of_cover {r : ℕ → ℕ} {P : Polynomial ℕ} (N : Polynomial ℕ) (hl : Hard r)
    (L : ∀ k, ViewObserver k) (hd : Small L P) (u : ∀ k, LayoutAt r k)
    (hc : ∀ k, Cover (native k) (publicSamples k) (u k) (L k) (N.eval k)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (L k))) := by
  obtain ⟨ε,hε,h⟩ := public_bound P hl
  refine negligible_of_le ?_ (negligible_polynomial_mul hε N)
  intro k
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (covered _ _ _ _ _ (hc k) _ (h k _ (hd k) (u k)))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch
