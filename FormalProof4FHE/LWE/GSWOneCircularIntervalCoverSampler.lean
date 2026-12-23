import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverAccept

/-! # Certifying a public simulator by counting successful generator seeds

Only the public mask is given to the coefficient circuit. Witnesses and
generator coins are used exclusively to lower bound its success rate. -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Sampler
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

section Counting
variable {X Y : Type} [DecidableEq Y] (S : Finset X) (f : X → Y)

/-- Number of ordered pairs of successful seeds giving the same mask. -/
def collisions : ℕ :=
  ∑ y ∈ S.image f, (S.filter fun x ↦ f x = y).card ^ 2

theorem coverage :
    S.card ^ 2 ≤ (S.image f).card * collisions S f := by
  have he : (∑ y ∈ S.image f, (S.filter fun x ↦ f x = y).card) = S.card := by
    simpa using (Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image f)
      (g := f) (fun x hx ↦ Finset.mem_image_of_mem f hx) (fun _ ↦ (1:ℕ)))
  have h := Finset.sum_mul_sq_le_sq_mul_sq (S.image f) (fun _ ↦ (1:ℝ))
    (fun y ↦ ((S.filter fun x ↦ f x = y).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  unfold collisions
  rw [← he]
  exact_mod_cast h

theorem count_pairs :
    collisions S f = ∑ x ∈ S, (S.filter fun z ↦ f z = f x).card := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image f)
    (g := f) (fun x hx ↦ Finset.mem_image_of_mem f hx)]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = ∑ _x ∈ S.filter (fun x ↦ f x = y), (S.filter fun z ↦ f z = y).card := by
      simp [sq]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]

end Counting

local notation "R" => Tensor.width
abbrev Mask (k : ℕ) := Fraction.Masks k (R k)

variable (D : Coefficients) {X : Type} (k : ℕ) (S : Finset X) (f : X → Mask k)

theorem rate (ok : ∀ x ∈ S, passes (issue D) k (f x)) (p : ℕ)
    (hs : Fintype.card (Mask k) * collisions S f ≤ p * S.card ^ 2)
    (hne : S.Nonempty) :
    1 ≤ (p:ℝ) * passRate (issue D) k := by
  let good := Finset.univ.filter (passes (issue D) k)
  have hg : S.image f ⊆ good := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok x hx⟩
  have hc := coverage S f
  have hpos : 0 < collisions S f := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hc
    exact (not_lt_of_ge hc) (pow_pos (Finset.card_pos.mpr hne) _)
  have hb : Fintype.card (Mask k) ≤ p * good.card := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [mul_assoc]
    exact hs.trans (Nat.mul_le_mul_left _ (hc.trans
      (Nat.mul_le_mul_right _ (Finset.card_le_card hg))))
  rw [passRate, probEvent_uniformSample, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ← mul_div_assoc, one_le_div (by positivity)]
  exact_mod_cast hb

theorem valid (A : Mask k) :
    passes (issue D) k A ↔ score A (D k A) (first k) (second k)
      (2^levelAt k) (narrowPrecision k) ≤ precision k := by
  simpa only [passes,issue,score,reduced,Equiv.apply_symm_apply] using
    Gates.Correction.pass_iff (Recycle.rows.symm A) (model (D k A)) (first k) (second k)
      (2^levelAt k) (narrowPrecision k) (precision k)

/-- A witness generator may be inefficient and many-to-one. Its hidden seed
is unavailable to D, whose polynomial circuit bound is required on all masks. -/
theorem circular {Seed : ℕ → Type} (P : Polynomial ℕ)
    (seeds : ∀ j, Finset (Seed j)) (draw : ∀ j, Seed j → Mask j)
    (O : ∀ j, ViewObserver j) {B : Polynomial ℕ}
    (hl : HardAt (fun j ↦ trials P j * R j)) (hd : Small O B)
    (hs : SmallDigits D)
    (h : ∀ᶠ j in Filter.atTop, (seeds j).Nonempty ∧
      Fintype.card (Mask j) * collisions (seeds j) (draw j) ≤
        P.eval j * (seeds j).card ^ 2 ∧
      ∀ x ∈ seeds j, score (draw j x) (D j (draw j x)) (first j) (second j)
        (2^levelAt j) (narrowPrecision j) ≤ precision j) :
    negligible (fun j ↦ ENNReal.ofReal (advantage (native j) (dimension j)
      (publicSamples j) (noise j) (O j))) := by
  refine circular_of_coefficients D P O hl hd ?_ hs
  filter_upwards [h] with j hj
  exact rate D j (seeds j) (draw j) (fun x hx ↦ (valid D j _).mpr (hj.2.2 x hx))
    _ hj.2.1 hj.1

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Sampler
