import FormalProof4FHE.LWE.GSWOneCircularWalshTreePivots

/-! # A common correlation bound on every adaptive path -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshTree

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct

open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal

/-! ## One uniform bound for all path-dependent choices -/

section

variable {n q m r t : ℕ}
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Coords" => Finset (Fin n)
local notation "Map" => Bits n → Bits q
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ
local notation "Rows" => Fin n → G
variable {χ : AddChar G ℂ} {T : Fin n → G} {B : ℝ}

/-- A bound for the product on every set of r or more positions. -/
structure Bound (χ : Dual) (T : Rows) (r : ℕ) (B : ℝ) : Prop where
  nonnegative : 0 ≤ B
  product : ∀ I : Coords, r ≤ I.card → (∏ i ∈ I, heavier (χ (T i))) ≤ B^2

noncomputable def radius (r h : ℕ) (χ : Dual) (T : Rows) :=
  envelope r (2^h) (χ ∘ T) ^ ((↑(2^(h+1) : ℕ) : ℝ)⁻¹)

omit [Fintype G] in
theorem radius_power (r h : ℕ) (χ : Dual) (T : Rows) :
    radius r h χ T ^ (2^(h+1)) = envelope r (2^h) (χ ∘ T) :=
  Real.rpow_inv_natCast_pow (envelope_nonneg _) (by positivity)

omit [Fintype G] in
theorem radius_bound (r h : ℕ) (χ : Dual) (T : Rows) :
    Bound χ T r (radius r h χ T) := by
  refine ⟨Real.rpow_nonneg (envelope_nonneg _) _,fun I hi ↦ ?_⟩
  apply le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^h ≠ 0) (sq_nonneg _)
  rw [← pow_mul,← pow_succ',radius_power]
  exact product_le (χ ∘ T) I hi

theorem mean_radius {b u h : ℕ} (χ : Dual) (ho : 2^h < addOrderOf χ)
    (ht : (16*b)^2 ≤ 2^h) (hb : 0 < b) (hn : n ≤ b*r) (hr : u*2^(h+1) ≤ r) :
    (𝔼 T : Rows, radius r h χ T) ≤ (1/2:ℝ)^u := by
  refine from_power hr ((NativeCube.mean_power _ _).trans ?_)
  simp only [radius_power]
  exact envelope_mean χ ho ht hb hn

theorem heavier_conj (z : ℂ) : heavier (conj z) = heavier z := by
  have he (b : Bool) : coin (conj z) b = coin z b := by
    rw [WalshProduct.coin,WalshProduct.coin]
    conv_rhs => rw [← Complex.norm_conj]
    cases b <;> simp [sign]
  rw [heavier,he,he]; rfl

theorem Bound.local_real (hb : Bound χ T r B) (A : Coords) (U : Rows)
    (hu : ∀ i ∉ A, heavier (χ (U i)) = heavier (χ (T i)))
    {L : Map} (hl : Stable L) (hq : q + r + A.card ≤ n)
    (f : Fn) (hf : ∀ s, |f s| ≤ 1) (he : ∀ u v, L u = L v → f u = f v) :
    ‖signal χ U f‖ ≤ B := by
  obtain ⟨I,hi,h⟩ := omits L hl.respects (show q + (r + A.card) ≤ n by omega)
    (fun _ hx s ↦ he _ _ (hl.shift hx s))
  have hr : r ≤ (I \ A).card := le_trans (by omega) (Finset.le_card_sdiff A I)
  have hd : Determines (I \ A) (spectrum f) := by
    intro x hx y hy hxy
    exact h x hx y hy (fun i hn ↦ hxy i fun h' ↦ hn (Finset.mem_sdiff.mp h').1)
  apply le_of_sq_le_sq _ hb.nonnegative
  refine (signal_sq χ U f hf).trans ((product_mass (χ ∘ U)
    (fun i ↦ χ.norm_apply (U i)) _ _ hd).trans ?_)
  refine le_trans (le_of_eq ?_) (hb.product _ hr)
  exact Finset.prod_congr rfl fun i hi ↦ hu i (Finset.mem_sdiff.mp hi).2

open LeftoverHash (binarySubsetSum)

theorem Bound.local_complex (hb : Bound χ T r B) (A : Coords) (U : Rows)
    (hu : ∀ i ∉ A, heavier (χ (U i)) = heavier (χ (T i)))
    {L : Map} (hl : Stable L) (hq : q + r + A.card ≤ n)
    (F : K → ℂ) (hf : ∀ s, ‖F s‖ ≤ 1) (he : ∀ u v, L u = L v → F u = F v) :
    ‖𝔼 s, F s * χ (binarySubsetSum U s)‖ ≤ B + B := by
  let a : Fn := fun s ↦ (F s).re
  let b : Fn := fun s ↦ (F s).im
  have ha := hb.local_real A U hu hl hq a
    (fun s ↦ (Complex.abs_re_le_norm _).trans (hf s))
    (fun u v h ↦ congrArg Complex.re (he u v h))
  have hb' := hb.local_real A U hu hl hq b
    (fun s ↦ (Complex.abs_im_le_norm _).trans (hf s))
    (fun u v h ↦ congrArg Complex.im (he u v h))
  have h : (𝔼 s, F s * χ (binarySubsetSum U s)) =
      signal χ U a + signal χ U b * Complex.I := by
    rw [signal,signal,Finset.expect_mul,← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    conv_lhs => rw [← Complex.re_add_im (F s)]
    unfold a b
    ring
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ha ?_)
  rwa [norm_mul,Complex.norm_I,mul_one]

end

/-! ## Separating the free phase from the pivot phase -/

section

variable {n q m r t : ℕ}
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Coords" => Finset (Fin n)
local notation "Map" => Bits n → Bits q
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ
local notation "Rows" => Fin n → G
variable {χ : AddChar G ℂ} {T : Fin n → G} {B : ℝ}
open LeftoverHash (binarySubsetSum)

/-- On the free positions the table only changes sign. -/
def freeRows (A : Coords) (T : Rows) (s : K) : Rows :=
  fun i ↦ if i ∈ A then 0 else if s i then -T i else T i

theorem free_coin (A : Coords) (χ : Dual) (T : Rows) (s : K) :
    ∀ i ∉ A, heavier (χ (freeRows A T s i)) = heavier (χ (T i)) := by
  intro i hi
  cases h : s i <;> simp [freeRows,h,hi,χ.map_neg_eq_conj,heavier_conj]

omit [Fintype G] in
theorem free_phase (T : Rows) (A : Coords) (c : K → K) (hc : ∀ x, Supported A (c x))
    (s x : K) :
    binarySubsetSum T (combine (changeBy A c x) s) =
      binarySubsetSum T (combine (c x) s) + binarySubsetSum (freeRows A T s) x := by
  unfold binarySubsetSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : i ∈ A
  · simp [freeRows,changeBy,dropSet,h,combine]
  cases hs : s i <;> cases hx : x i <;>
    simp [freeRows,changeBy,dropSet,h,combine,hc x i h,hx,hs]

theorem Bound.on_path (hb : Bound χ T r B) {C A : Coords} {L : Map} {M : K → Bits m}
    {c : K → K} (hc : Correct C L A c) (hl : Stable L) (hm : Stable M)
    (hq : C.card + 2*q + m + r ≤ n)
    (f : Fn) (hf : ∀ s, |f s| ≤ 1) (he : ∀ u v, M u = M v → f u = f v) (s : K) :
    ‖𝔼 x, (f (combine (changeBy A c x) s) : ℂ) *
      χ (binarySubsetSum T (combine (changeBy A c x) s))‖ ≤ B + B := by
  let F := fun x ↦ (f (combine (changeBy A c x) s) : ℂ) *
    χ (binarySubsetSum T (combine (c x) s))
  have hn : q + m + r + A.card ≤ n := by have := hc.size; omega
  simp only [free_phase T A c hc.confined,χ.map_add_eq_mul,← mul_assoc]
  refine hb.local_complex A _ (free_coin A χ T s) ((hl.stack hm).drop A) hn F ?_ ?_
  · intro x
    simpa only [F,norm_mul,χ.norm_apply,mul_one,Complex.norm_real,Real.norm_eq_abs]
      using hf (combine (changeBy A c x) s)
  intro x y h
  obtain ⟨h₁,h₂⟩ := hc.same hm s x y h
  unfold F
  rw [he _ _ h₂,h₁]

end

/-! ## Weighted paths and averaging over path-preserving shifts -/

section

variable {n q m r t : ℕ}
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Coords" => Finset (Fin n)
local notation "Map" => Bits n → Bits q
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ
local notation "Rows" => Fin n → G
variable {χ : AddChar G ℂ} {T : Fin n → G} {B : ℝ}
open LeftoverHash (binarySubsetSum)

def Fixed {α : Type} (C : Coords) (L : Map) (W : K → α) :=
  ∀ z, (∀ i ∈ C, z i = false) → L z = L emptyBits → ∀ s, W (combine z s) = W s

noncomputable def mass (W : Fn) := 𝔼 s, |W s|

omit [Fintype G] in
/-- Replacing the random input by its translate costs no probability
because the multiplier is unchanged under all these translations. -/
theorem rerandomize (χ : Dual) (T : Rows) {C A : Coords} {L : Map} {c : K → K}
    (hc : Correct C L A c) {W : Fn} (hw : Fixed C L W) (f : Fn) :
    signal χ T (W*f) =
      𝔼 s, (W s : ℂ) * 𝔼 x, (f (combine (changeBy A c x) s) : ℂ) *
        χ (binarySubsetSum T (combine (changeBy A c x) s)) := by
  simp only [Finset.mul_expect]
  rw [Finset.expect_comm]
  symm
  refine Eq.trans (b := 𝔼 _x : K, signal χ T (W*f)) ?_
    (Finset.expect_const Finset.univ_nonempty _)
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  apply Fintype.expect_equiv (Parity.flipBy (changeBy A c x))
  intro s
  simp only [Parity.flipBy,Equiv.coe_fn_mk,Pi.mul_apply,Complex.ofReal_mul,mul_assoc,
    hw _ (hc.keeps x) (hc.kernel x)]

theorem Bound.weighted (hb : Bound χ T r B) {C : Coords} {L : Map} {M : K → Bits m}
    {W : Fn} (hw : Fixed C L W) (hl : Stable L) (hm : Stable M)
    (hq : C.card + 2*q + m + r ≤ n)
    (f : Fn) (hf : ∀ s, |f s| ≤ 1) (he : ∀ u v, M u = M v → f u = f v) :
    ‖signal χ T (W*f)‖ ≤ mass W * (B+B) := by
  obtain ⟨A,c,hc⟩ := correction C hl
  rw [rerandomize χ T hc hw,mass,Finset.expect_mul]
  refine (norm_mean _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb.on_path hc hl hm hq f hf he s) (abs_nonneg _)

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshTree
