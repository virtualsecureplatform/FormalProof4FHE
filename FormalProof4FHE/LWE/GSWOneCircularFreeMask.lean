import FormalProof4FHE.LWE.GSWOneCircularMixedBasis
import FormalProof4FHE.LWE.BlockBinaryReduction

/-! # Independent uniform masks on the linear and weighted quadratic secret coordinates -/

open Matrix OracleComp
open scoped Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask
open GSWSelfKey Recycle MixedBasis Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

section Counting
variable {M : Type} [Monoid M] [Fintype M] [SampleableType M] [SampleableType Mˣ]
  (P Q : M → ProbComp Bool)

theorem on_units (h : ∀ x, ¬ IsUnit x → Pr[= true | P x] = Pr[= true | Q x]) :
    (Fintype.card M : ℝ) * (($ᵗ M >>= P).boolDistAdvantage ($ᵗ M >>= Q)) =
    (Fintype.card Mˣ : ℝ) * (($ᵗ Mˣ >>= fun u ↦ P u.val).boolDistAdvantage
      ($ᵗ Mˣ >>= fun u ↦ Q u.val)) := by
  let f (x : M) := Pr[= true | P x].toReal - Pr[= true | Q x].toReal
  have he : ∑ u : Mˣ, f u.val = ∑ x : M, f x := by
    refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ (fun _ ↦ rfl)
    intro x hx
    have hn : ¬ IsUnit x := fun hu ↦ hx ⟨hu.unit, rfl⟩
    simp [f, h x hn]
  have hm : (0:ℝ) < Fintype.card M := by positivity
  have hu : (0:ℝ) < Fintype.card Mˣ := by positivity
  unfold ProbComp.boolDistAdvantage
  simp only [BlockBinary.probOutput_bind_uniform_fintype_toReal, ← sub_div,
    ← Finset.sum_sub_distrib, abs_div, abs_of_pos hm, abs_of_pos hu,
    mul_div_cancel₀ _ hm.ne', mul_div_cancel₀ _ hu.ne']
  exact congrArg abs he.symm

end Counting

abbrev Coeff (k : ℕ) := Matrix (Index (dimension k)) (Index (dimension k)) (ZMod (modulus k))
abbrev Raw (k : ℕ) := BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k).choose 2)

noncomputable def project (k : ℕ) (U : (Coeff k)ˣ) : SmallBasis k :=
  if hk : 1 ≤ k then
    Units.map ((ZMod.castHom (digit_dvd k hk) (ZMod (digitMod k))).mapMatrix.toMonoidHom) U
  else 1

theorem scaled {k : ℕ} (hk : 1 ≤ k) (x y : ZMod (modulus k))
    (h : ZMod.castHom (digit_dvd k hk) (ZMod (digitMod k)) x =
         ZMod.castHom (digit_dvd k hk) (ZMod (digitMod k)) y) :
    2 ^ cutoff k * x = 2 ^ cutoff k * y := by
  have hd : digitMod k ∣ (x-y).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hh := map_sub (ZMod.castHom (digit_dvd k hk) (ZMod (digitMod k))) x y
    rw [h, sub_self] at hh
    simpa using (show ((x-y).val : ZMod (digitMod k)) = 0 by
      rw [← map_natCast (ZMod.castHom (digit_dvd k hk) (ZMod (digitMod k))),
        ZMod.natCast_zmod_val, hh])
  rw [← sub_eq_zero, ← mul_sub, ← ZMod.natCast_zmod_val (x-y)]
  have he : modulus k = 2 ^ cutoff k * digitMod k := by
    have : 2 ≤ scale k := by unfold scale; omega
    unfold modulus cutoff digitMod
    rw [← pow_add, Nat.sub_add_cancel (by nlinarith)]
  simpa using (ZMod.natCast_eq_zero_iff _ (modulus k)).mpr
    (show modulus k ∣ 2 ^ cutoff k * (x-y).val from
      dvd_trans (dvd_of_eq he) (mul_dvd_mul_left _ hd))


theorem phase {k : ℕ} (hk : 1 ≤ k) (U : (Coeff k)ˣ) (s : Fin (dimension k) → Bool) :
    signal (cutoff k) s ᵥ* U.val =
      signal (cutoff k) s ᵥ* (expand (project k U)).val := by
  have h := reduce (project k U) (digit_dvd k hk)
  funext j
  unfold vecMul dotProduct
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he := congrArg (fun X ↦ X i j) h
  rw [project, dite_eq_left hk] at he
  have hs := scaled hk (U.val i j) ((expand (project k U)).val i j)
    (by rw [project, dite_eq_left hk]; exact he.symm)
  unfold signal
  split
  · simpa only [neg_mul] using congrArg Neg.neg hs
  · simp

variable (k : ℕ)

def draw (B : Coeff k) : ProbComp (Raw k) := do
  let s ← $ᵗ (Fin (dimension k) → Bool)
  let e ← ProbComp.sampleIID ((dimension k).choose 2) (narrow k)
  let A ← $ᵗ Table (Vec (modulus k) (dimension k)) ((dimension k).choose 2)
  pure (encode (binaryEmbed s) A (e + signal (cutoff k) s ᵥ* B))

theorem draw_eq (hk : 1 ≤ k) (U : (Coeff k)ˣ) :
    draw k U.val = mixed (expand (project k U)) (cutoff k) (narrow k) := by
  simp only [draw, mixed, phase hk U]

variable (O : ∀ i, ViewObserver i)

noncomputable def check (B : Coeff k) (X : Raw k) : ProbComp Bool :=
  if h : IsUnit B then
    MixedBasis.test (expand (project k h.unit)) (cutoff k) (native k) (publicSamples k)
      (wideRadius k) (retries k) (O k) X
  else pure false

noncomputable def play (B : Coeff k) := draw k B >>= check k O B
def randomTable (q n : ℕ) [NeZero q] := $ᵗ BatchTranscript (ZMod q) n (n.choose 2)
noncomputable def ideal (B : Coeff k) := (randomTable (modulus k) (dimension k)) >>= check k O B

noncomputable def expense :=
  (($ᵗ Coeff k) >>= play k O).boolDistAdvantage (($ᵗ Coeff k) >>= ideal k O)

noncomputable local instance unitsSampler (i : ℕ) : SampleableType (Coeff i)ˣ :=
  SampleableType.ofFintype _

noncomputable def law (i : ℕ) : ProbComp (SmallBasis i) :=
  project i <$> ($ᵗ (Coeff i)ˣ)

noncomputable def restricted (i : ℕ) :=
  MixedBasis.tableGap O (fun j ↦ expand <$> law j) i

set_option maxHeartbeats 180000 in
theorem counts (hk : 1 ≤ k) :
    (Fintype.card (Coeff k) : ℝ) * expense k O =
    (Fintype.card (Coeff k)ˣ : ℝ) * restricted O k := by
  have h : ∀ x, ¬ IsUnit x → Pr[= true | play k O x] = Pr[= true | ideal k O x] := by
    intro x hx
    unfold play ideal check
    simp [hx]
  unfold expense
  rw [on_units _ _ h]
  have ht (U : (Coeff k)ˣ) :
      check k O U.val = MixedBasis.test (expand (project k U)) (cutoff k) (native k)
        (publicSamples k) (wideRadius k) (retries k) (O k) := by
    funext X
    rw [check, dite_eq_left U.isUnit, show U.isUnit.unit = U from Units.ext rfl]
  simp only [play, ideal, ht, draw_eq k hk, restricted, MixedBasis.tableGap, MixedBasis.gap,
    law, bind_map_left, randomTable]
  with_reducible_and_instances congr 4
  exact Subsingleton.elim _ _

theorem bounds (hk : 1 ≤ k) :
    expense k O ≤ restricted O k ∧
    restricted O k ≤ (↑(samples k + 1 : ℕ) : ℝ) * expense k O := by
  have hm : (0:ℝ) < Fintype.card (Coeff k) := by positivity
  have hu : (0:ℝ) < Fintype.card (Coeff k)ˣ := by positivity
  have h₁ : Fintype.card (Coeff k)ˣ ≤ Fintype.card (Coeff k) :=
    Fintype.card_le_of_injective Units.val Units.val_injective
  have h₂ : Fintype.card (Coeff k) ≤ (samples k + 1) * Fintype.card (Coeff k)ˣ :=
    Tensor.Frame.Leading.fraction (show modulus k = 2^(scale k ^ 2) by unfold modulus; rfl)
      (by unfold scale; positivity) (samples k)
  constructor
  · apply le_of_mul_le_mul_left _ hm
    rw [counts k O hk]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) (abs_nonneg _)
  · apply le_of_mul_le_mul_left _ hu
    rw [← counts k O hk, ← mul_assoc, mul_comm (↑(Fintype.card (Coeff k)ˣ) : ℝ), ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₂) (abs_nonneg _)

theorem circular_iff_free
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (expense k O)) := by
  rw [circular_iff_dense O law hz]
  constructor
  · intro h
    refine negligible_of_eventuallyLE ?_ h
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact ENNReal.ofReal_le_ofReal (bounds k O hk).1
  · intro h
    let P : Polynomial ℕ := (2 * (Polynomial.X + 1)^5)^2 + 1
    refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul h P)
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hp : P.eval k = dimension k ^ 2 + 1 := by
      simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
        RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
    have hs : samples k ≤ dimension k ^ 2 := by
      unfold samples
      rw [Nat.choose_two_right, sq]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    rw [hp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((bounds k O hk).2.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right hs 1)) (abs_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask
