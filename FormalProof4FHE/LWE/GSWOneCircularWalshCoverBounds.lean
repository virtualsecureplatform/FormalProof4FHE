import FormalProof4FHE.LWE.GSWOneCircularWalshTreeSecurity

/-! # A weighted cover for the Walsh comparison -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshCover

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct

open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal

open WalshBand (band middle cut_square contrast retained scale_cancel)
open WalshTree (Bound radius radius_bound mean_radius Stable)
open Filter

/-! ## A fractional cover of Walsh frequencies by coordinate graphs -/

section

variable {n r m b u h a w : ℕ}
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Coords" => Finset (Fin n)
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {χ : AddChar G ℂ} {T : Fin n → G} {B : ℝ}

/-- Fractionally cover a frequency set by graphs. The coordinates omitted
in the reconstruction may be different for each graph. -/
def Cover (r a : ℕ) (Z : Finset K) :=
  ∃ (J : Type) (_ : Fintype J) (p : J → ℝ) (I : J → Coords) (S : J → Finset K),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) ≤ ((2:ℝ)^a)^2 ∧
    (∀ i, r ≤ (I i).card ∧ Determines (I i) (S i)) ∧
    ∀ w ∈ Z, 1 ≤ ∑ i, if w ∈ S i then p i else 0

theorem Cover.restrict {Z Y : Finset K} (h : Cover r a Z) (he : Y ⊆ Z) : Cover r a Y := by
  obtain ⟨J,hJ,p,I,S,hp,hm,hs,hz⟩ := h
  exact ⟨J,hJ,p,I,S,hp,hm,hs,fun w hw ↦ hz w (he hw)⟩

theorem union_bound {J : Type} [Fintype J] (Z : Finset K) (S : J → Finset K)
    (p : J → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hz : ∀ w ∈ Z, 1 ≤ ∑ i, if w ∈ S i then p i else 0)
    (g : K → ℝ) (hg : ∀ w, 0 ≤ g w) :
    (∑ w ∈ Z, g w) ≤ ∑ i, p i * ∑ w ∈ S i, g w := by
  calc
    _ ≤ ∑ w ∈ Z, (∑ i, if w ∈ S i then p i else 0) * g w :=
      Finset.sum_le_sum fun w hw ↦ le_mul_of_one_le_left (hg w) (hz w hw)
    _ ≤ _ := by
      simp only [Finset.sum_mul,ite_mul,zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_filter,Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ (Finset.mem_filter.mp hw).2)
        fun w _ _ ↦ mul_nonneg (hp i) (hg w)

theorem bound (hb : Bound χ T r B) (f : Fn) (hf : ∀ s, |f s| ≤ 1)
    {Z : Finset K} (hc : Cover r a Z) :
    ‖signal χ T (WalshBand.part f Z)‖ ≤ (2:ℝ)^a * B := by
  obtain ⟨J,hJ,p,I,S,hp,hm,hs,hz⟩ := hc
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) hb.nonnegative)
  refine (cut_square χ T f hf Z).trans ?_
  refine (union_bound Z S p hp hz _ (fun _ ↦ sq_nonneg _)).trans ?_
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hp i)
  simp only [factor_sq]
  exact (product_mass (χ ∘ T) (fun j ↦ χ.norm_apply _) _ _ (hs i).2).trans
    (hb.product _ (hs i).1)

end

/-! ## Removing a covered part of the middle band -/

section

variable {n r m b u h a w : ℕ}
local notation "K" => Bits n
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Rows" => Fin n → G
local notation "Test" => (Fin n → G) → G → Bits n → ℝ
variable {χ : AddChar G ℂ} {T : Fin n → G} {B : ℝ}

/-- The total cover weight is allowed to be as large as 2^(2a).
It suffices to add a to the exponent in the product bound. -/
theorem extraction (D : G → G) (hd : NativeCube.Representative h D)
    (hg : ∀ x : G, (2^w : ℕ) • x = 0) (J : Test)
    (Z : Rows → G → Finset K)
    (ht : (16*b)^2 ≤ 2^h) (hb : 0 < b) (hn : n ≤ b*r) (hr : (a+u)*2^(h+1) ≤ r)
    (hf : ∀ T z s, |J T z s| ≤ 1) (hi : ∀ T z, Cover r a (Z T z)) :
    |contrast D (fun T z ↦ WalshBand.part (J T z) (Z T z))| ≤
      Fintype.card G * (1/2:ℝ)^u := by
  refine comparison D hd hg _ (by positivity) ?_
  intro χ ho
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun z _ ↦ ?_
  refine (Finset.expect_le_expect fun T _ ↦
    bound (radius_bound _ h χ T) _ (hf T z) (hi T z)).trans ?_
  rw [← Finset.mul_expect]
  refine (mul_le_mul_of_nonneg_left (mean_radius χ ho ht hb hn hr) (by positivity)).trans_eq ?_
  rw [pow_add,← mul_assoc,← mul_pow]
  norm_num

/-- A public choice of frequencies can be discarded even when it depends
on the test, all the projection coins and the reported image. -/
theorem discard (D : G → G) (hd : NativeCube.Representative h D)
    (hg : ∀ x : G, (2^w : ℕ) • x = 0) (J : Test)
    (Z : Rows → G → Finset K)
    (ht : (16*b)^2 ≤ 2^h) (hb : 0 < b) (hn : n ≤ b*r) (hr : (a+u)*2^(h+1) ≤ r)
    (hf : ∀ T z s, |J T z s| ≤ 1) (hi : ∀ T z, Cover r a (Z T z)) :
    |contrast D (retained J) - contrast D
      (fun T z ↦ WalshBand.part (J T z) (band (J T z) \ Z T z))| ≤
        Fintype.card G * (1/2:ℝ)^u := by
  rw [← WalshBand.contrast_sub]
  have he (T : Rows) (z : G) (s : K) :
      retained J T z s - WalshBand.part (J T z) (band (J T z) \ Z T z) s =
        WalshBand.part (J T z) (band (J T z) ∩ Z T z) s := by
    unfold retained middle WalshBand.part
    rw [sub_eq_iff_eq_add,add_comm]
    have hs (A B : Finset K) : A \ B = A \ (A ∩ B) := by ext; simp
    rw [hs (band (J T z)) (Z T z)]
    exact (Finset.sum_sdiff Finset.inter_subset_left).symm
  simp only [show retained J - (fun T z ↦ WalshBand.part (J T z) (band (J T z) \ Z T z)) =
    fun T z ↦ WalshBand.part (J T z) (band (J T z) ∩ Z T z) from
      funext fun T ↦ funext fun z ↦ funext (he T z)]
  exact extraction _ hd hg _ _ ht hb hn hr hf
    fun T z ↦ (hi T z).restrict Finset.inter_subset_right

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshCover
