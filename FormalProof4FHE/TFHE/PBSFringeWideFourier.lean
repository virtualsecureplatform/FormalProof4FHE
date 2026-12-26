module
public import FormalProof4FHE.TFHE.PBSFringeCheck
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing Classical
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.FringeWide
open Double Triple.Dormant Fiber Smooth Rectangle Exposure

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-!
# Fourier dual-subspace Legendre-Fenchel engine and balanced base-4 digit identity
-/

/-! ## Section 1: Exact balanced base-4 digit identity for `Rectangle.tag` -/

def digTag (d : Fin 4) : Bool → ZMod 2 :=
  fun b => if b then (if d.val = 0 then 1 else 0) else (d.val : ZMod 2)

def wordTag (q : Fin 16384) : Tag :=
  fun r => digTag ⟨(q.val / 4 ^ r.val) % 4, Nat.mod_lt _ (by decide)⟩

def qWord (x : ℤ) : Fin 16384 :=
  ⟨(((x + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ)) / 262144).toNat, by
    have h0 : 0 ≤ (x + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) :=
      Int.emod_nonneg _ (by decide)
    have h1 : (x + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) < 2 ^ 32 :=
      Int.emod_lt_of_pos _ (by decide)
    omega⟩

def rWord (x : ℤ) : Fin 262144 :=
  ⟨(((x + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ)) % 262144).toNat, by
    have h0 : 0 ≤ ((x + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ)) % 262144 :=
      Int.emod_nonneg _ (by decide)
    have h1 : ((x + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ)) % 262144 < 262144 :=
      Int.emod_lt_of_pos _ (by decide)
    omega⟩

theorem tail_offset_2_7 : Tail.offset 2 7 = 10922 := by
  decide

private theorem digTag_aux (d : ℕ) (hd : d < 4) (b : Bool) :
    (if b = true then (if (d : ℤ) - 2 = -2 then (1 : ZMod 2) else 0)
      else (((d : ℤ) - 2 : ℤ) : ZMod 2)) =
      if b = true then (if d = 0 then (1 : ZMod 2) else 0) else (d : ZMod 2) := by
  cases b <;> interval_cases d <;> decide

theorem tag_eq_wordTag (x : ℤ) : Rectangle.tag x = wordTag (qWord x) := by
  funext r b
  unfold Rectangle.tag wordTag digTag qWord Rectangle.bit Rectangle.high signedDigit Tail.digit
  rw [tail_offset_2_7]
  simp only [show (32 : ℕ) - 7 * 2 = 18 by decide, show (halfStep 18 : ℤ) = 131072 by decide,
    show (halfStep 2 : ℤ) = 2 by decide, show (2 : ℤ) ^ 18 = 262144 by decide,
    show (2 : ℤ) ^ 2 = 4 by decide, Int.cast_ite, Int.cast_one, Int.cast_zero]
  set m : ℤ := (x + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ)
  have hm0 : 0 ≤ m := Int.emod_nonneg _ (by decide)
  set q : ℕ := (m / 262144).toNat
  have hq : (q : ℤ) = m / 262144 := Int.toNat_of_nonneg (Int.ediv_nonneg hm0 (by decide))
  have hdiv : (m / 262144) / (4 : ℤ) ^ r.val % 4 = ((q / 4 ^ r.val) % 4 : ℕ) := by
    rw [← hq]
    norm_cast
  have haux := digTag_aux ((q / 4 ^ r.val) % 4) (Nat.mod_lt _ (by decide)) b
  rw [hdiv]
  exact haux

theorem word_decomp (x : ℤ) :
    (x + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) =
      262144 * ((qWord x).val : ℤ) + ((rWord x).val : ℤ) := by
  unfold qWord rWord
  set m : ℤ := (x + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ)
  have hm0 : 0 ≤ m := Int.emod_nonneg _ (by decide)
  have hq : ((m / 262144).toNat : ℤ) = m / 262144 :=
    Int.toNat_of_nonneg (Int.ediv_nonneg hm0 (by decide))
  have hr : ((m % 262144).toNat : ℤ) = m % 262144 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  rw [hq, hr]
  exact (Int.mul_ediv_add_emod m 262144).symm

/-- Bijection `Word ≃ Fin 16384 × Fin 262144` aligned with `qWord (-x - y)` and `rWord (-x - y)`. -/
def qrOfWord (y : ℤ) (x : Word) : Fin 16384 × Fin 262144 :=
  (qWord (-(x.val : ℤ) - y), rWord (-(x.val : ℤ) - y))

theorem qrOfWord_bijective (y : ℤ) : Function.Bijective (qrOfWord y) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro x₁ x₂ h
    have hq : ((qWord (-(x₁.val : ℤ) - y)).val : ℤ) = ((qWord (-(x₂.val : ℤ) - y)).val : ℤ) :=
      congrArg (fun p => (p.1.val : ℤ)) h
    have hr : ((rWord (-(x₁.val : ℤ) - y)).val : ℤ) = ((rWord (-(x₂.val : ℤ) - y)).val : ℤ) :=
      congrArg (fun p => (p.2.val : ℤ)) h
    have h1 := word_decomp (-(x₁.val : ℤ) - y)
    have h2 := word_decomp (-(x₂.val : ℤ) - y)
    have heq : (-(x₁.val : ℤ) - y + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) =
        (-(x₂.val : ℤ) - y + 262144 * 10922 + 131072) % (2 ^ 32 : ℤ) := by
      rw [h1, h2, hq, hr]
    apply Fin.ext
    have hx1 : (x₁.val : ℤ) < 2 ^ 32 := by exact_mod_cast x₁.isLt
    have hx2 : (x₂.val : ℤ) < 2 ^ 32 := by exact_mod_cast x₂.isLt
    have hdiff : ((x₂.val : ℤ) - (x₁.val : ℤ)) % (2 ^ 32 : ℤ) = 0 := by
      have := congrArg (fun z => (z - (-(x₂.val : ℤ) - y + 262144 * 10922 + 131072)) % (2 ^ 32 : ℤ)) heq
      simp only [Int.emod_sub_emod] at this
      have hL : (-(x₁.val : ℤ) - y + 262144 * 10922 + 131072 -
          (-(x₂.val : ℤ) - y + 262144 * 10922 + 131072)) = (x₂.val : ℤ) - (x₁.val : ℤ) := by ring
      rw [hL, sub_self, Int.zero_emod] at this
      exact this
    omega
  · simp only [Fintype.card_prod, Fintype.card_fin]
    decide

def qrEquiv (y : ℤ) : Word ≃ Fin 16384 × Fin 262144 :=
  Equiv.ofBijective (qrOfWord y) (qrOfWord_bijective y)

/-! ## Section 2: `ZMod 2` Fourier inversion and coset block-echelon Legendre-Fenchel -/

section SubspaceFourier

def dot {ι : Type*} [Fintype ι] (ξ z : ι → ZMod 2) : ZMod 2 :=
  ∑ i, ξ i * z i

def chi {ι : Type*} [Fintype ι] (ξ z : ι → ZMod 2) : ℝ :=
  if dot ξ z = 0 then 1 else -1

private theorem sign_add (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℝ) else -1) =
      (if a = 0 then (1 : ℝ) else -1) * (if b = 0 then (1 : ℝ) else -1) := by
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun ⟨x, hx⟩ => by
    interval_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by intro h; exact absurd (congrArg ZMod.val h) (by decide)
  have h11 : (1 : ZMod 2) + 1 = 0 := by apply Fin.ext; decide
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
  · simp
  · simp [h10]
  · simp [h10]
  · simp [h10, h11]

theorem dot_add_left {ι : Type*} [Fintype ι] (ξ η z : ι → ZMod 2) :
    dot (ξ + η) z = dot ξ z + dot η z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot_add_right {ι : Type*} [Fintype ι] (ξ z w : ι → ZMod 2) :
    dot ξ (z + w) = dot ξ z + dot ξ w := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_smul_left {ι : Type*} [Fintype ι] (c : ZMod 2) (ξ z : ι → ZMod 2) :
    dot (c • ξ) z = c * dot ξ z := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

theorem dot_smul_right {ι : Type*} [Fintype ι] (c : ZMod 2) (ξ z : ι → ZMod 2) :
    dot ξ (c • z) = c * dot ξ z := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]

theorem chi_add_left {ι : Type*} [Fintype ι] (ξ η z : ι → ZMod 2) :
    chi (ξ + η) z = chi ξ z * chi η z := by
  unfold chi
  rw [dot_add_left]
  exact sign_add _ _

theorem chi_add_right {ι : Type*} [Fintype ι] (ξ z w : ι → ZMod 2) :
    chi ξ (z + w) = chi ξ z * chi ξ w := by
  unfold chi
  rw [dot_add_right]
  exact sign_add _ _

theorem chi_zero_left {ι : Type*} [Fintype ι] (z : ι → ZMod 2) : chi 0 z = 1 := by
  simp [chi, dot]

theorem chi_zero_right {ι : Type*} [Fintype ι] (ξ : ι → ZMod 2) : chi ξ 0 = 1 := by
  simp [chi, dot]

theorem chi_abs {ι : Type*} [Fintype ι] (ξ z : ι → ZMod 2) : |chi ξ z| = 1 := by
  unfold chi
  split_ifs <;> norm_num

/-- Finite set of elements of a `ZMod 2`-submodule, avoiding `Subtype.fintype` unification. -/
def subFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (W : Submodule (ZMod 2) E) : Finset E :=
  Finset.univ.filter (· ∈ W)

theorem mem_subFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    {W : Submodule (ZMod 2) E} {x : E} : x ∈ subFinset W ↔ x ∈ W := by
  simp [subFinset]

theorem card_subFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (W : Submodule (ZMod 2) E) :
    (subFinset W).card = 2 ^ Module.finrank (ZMod 2) W := by
  let b := Module.finBasis (ZMod 2) W
  have h1 : (subFinset W).card = Fintype.card W := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.val, mem_subFinset.mp x.property⟩
        invFun := fun x => ⟨x.val, mem_subFinset.mpr x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1]
  have he : Fintype.card W = Fintype.card (Fin (Module.finrank (ZMod 2) W) → ZMod 2) :=
    Fintype.card_congr b.equivFun.toEquiv
  rw [he, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Orthogonal complement of a `ZMod 2`-submodule of `ι → ZMod 2`. -/
def orth {ι : Type*} [Fintype ι] (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := { ξ | ∀ y ∈ V, dot ξ y = 0 }
  add_mem' h1 h2 y hy := by rw [dot_add_left, h1 y hy, h2 y hy, add_zero]
  zero_mem' y _ := by simp [dot]
  smul_mem' c ξ h y hy := by rw [dot_smul_left, h y hy, mul_zero]

theorem finrank_orth_ge {ι : Type*} [Fintype ι] (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    Fintype.card ι ≤ Module.finrank (ZMod 2) V + Module.finrank (ZMod 2) (orth V) := by
  let dualMap : (ι → ZMod 2) →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun ξ =>
        { toFun := fun y => dot ξ y.val
          map_add' := fun y₁ y₂ => dot_add_right ξ y₁.val y₂.val
          map_smul' := fun c y => by
            simp only [RingHom.id_apply, smul_eq_mul]
            exact dot_smul_right c ξ y.val }
      map_add' := fun ξ η => by ext y; exact dot_add_left ξ η y.val
      map_smul' := fun c ξ => by ext y; exact dot_smul_left c ξ y.val }
  have hker : LinearMap.ker dualMap = orth V := by
    ext ξ
    simp only [LinearMap.mem_ker, dualMap, LinearMap.coe_mk, AddHom.coe_mk, orth,
      Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
      LinearMap.ext_iff, LinearMap.zero_apply]
    exact ⟨fun h y hy => h ⟨y, hy⟩, fun h y => h y.val y.property⟩
  have h2 := LinearMap.finrank_range_add_finrank_ker dualMap
  rw [hker, Module.finrank_pi] at h2
  have h3 : Module.finrank (ZMod 2) (LinearMap.range dualMap) ≤
      Module.finrank (ZMod 2) (V →ₗ[ZMod 2] ZMod 2) := Submodule.finrank_le _
  have h4 : Module.finrank (ZMod 2) (V →ₗ[ZMod 2] ZMod 2) = Module.finrank (ZMod 2) V :=
    Module.finrank_linearMap_self (R := ZMod 2) (S := ZMod 2) (M := V)
  omega

/-- Double orthogonal complement: `z ∈ V ↔ ∀ ξ ∈ orth V, dot ξ z = 0`. -/
theorem mem_iff_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Submodule (ZMod 2) (ι → ZMod 2)) (z : ι → ZMod 2) :
    z ∈ V ↔ ∀ ξ ∈ orth V, dot ξ z = 0 := by
  constructor
  · intro hz ξ hξ
    exact hξ z hz
  · intro hz
    by_contra hnot
    have hne : (Submodule.mkQ V) z ≠ 0 := by
      intro h0
      exact hnot ((Submodule.Quotient.mk_eq_zero V).mp h0)
    let b := Module.finBasis (ZMod 2) ((ι → ZMod 2) ⧸ V)
    have hex : ∃ i, b.coord i ((Submodule.mkQ V) z) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      apply b.equivFun.injective
      ext i
      simpa [Module.Basis.equivFun_apply] using hall i
    obtain ⟨i0, hi0⟩ := hex
    let φ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (b.coord i0).comp (Submodule.mkQ V)
    let ξ : ι → ZMod 2 := fun i => φ (Pi.single i 1)
    have hφ : ∀ x, φ x = dot ξ x := by
      intro x
      have hx : x = ∑ i, x i • Pi.single i (1 : ZMod 2) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dot, ξ]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hξ : ξ ∈ orth V := by
      intro y hy
      rw [← hφ y]
      have hq : (Submodule.mkQ V) y = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hy
      simp [φ, hq]
    have h0 := hz ξ hξ
    rw [← hφ z] at h0
    exact hi0 h0

/-- Exact Fourier inversion for membership in any `ZMod 2`-submodule `V`. -/
theorem fourier_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Submodule (ZMod 2) (ι → ZMod 2)) (z : ι → ZMod 2) :
    flag (z ∈ V) =
      (1 / (2 ^ Module.finrank (ZMod 2) (orth V) : ℝ)) *
        ∑ ξ ∈ subFinset (orth V), chi ξ z := by
  by_cases hz : z ∈ V
  · rw [flag_true hz]
    have hall : ∀ ξ ∈ subFinset (orth V), chi ξ z = 1 := fun ξ hξ => by
      simp [chi, (mem_subFinset.mp hξ) z hz]
    rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_subFinset, Nat.cast_pow, Nat.cast_ofNat, one_div]
    exact (inv_mul_cancel₀ (by positivity)).symm
  · rw [flag_false hz]
    have hex : ∃ η ∈ orth V, dot η z = 1 := by
      have hn := mt (mem_iff_orth V z).mpr hz
      push Not at hn
      obtain ⟨η, hη, hne⟩ := hn
      refine ⟨η, hη, ?_⟩
      have h2 : dot η z = 0 ∨ dot η z = 1 := by
        rcases h : dot η z with ⟨x, hx⟩
        interval_cases x
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h2 with h0 | h1
      · exact False.elim (hne h0)
      · exact h1
    obtain ⟨η, hη, hdotη⟩ := hex
    have hchi_neg : chi η z = -1 := by simp [chi, hdotη]
    have hshift : (∑ ξ ∈ subFinset (orth V), chi ξ z) =
        ∑ ξ ∈ subFinset (orth V), chi (η + ξ) z := by
      refine (Finset.sum_bij (fun ξ _ => η + ξ) ?_ ?_ ?_ ?_).symm
      · intro ξ hξ
        exact mem_subFinset.mpr ((orth V).add_mem hη (mem_subFinset.mp hξ))
      · intro ξ₁ _ ξ₂ _ h
        exact add_left_cancel h
      · intro ξ hξ
        refine ⟨ξ - η, mem_subFinset.mpr ((orth V).sub_mem (mem_subFinset.mp hξ) hη), by abel⟩
      · intro _ _; rfl
    have hneg : (∑ ξ ∈ subFinset (orth V), chi (η + ξ) z) =
        -(∑ ξ ∈ subFinset (orth V), chi ξ z) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [chi_add_left, hchi_neg]
      ring
    have hsum0 : (∑ ξ ∈ subFinset (orth V), chi ξ z) = 0 := by linarith
    rw [hsum0, mul_zero]

/-- Top-`2^k` average of a nonnegative function `h : (β → ZMod 2) → ℝ`. -/
def topAvg {β : Type*} [Fintype β] (h : (β → ZMod 2) → ℝ) (k : ℕ) : ℝ :=
  if hne : (Finset.univ.filter (fun S : Finset (β → ZMod 2) => S.card = 2 ^ k)).Nonempty then
    ((Finset.univ.filter (fun S : Finset (β → ZMod 2) => S.card = 2 ^ k)).sup' hne
      (fun S => ∑ x ∈ S, h x)) / (2 ^ k : ℝ)
  else 0

theorem sum_le_topAvg {β : Type*} [Fintype β] (h : (β → ZMod 2) → ℝ)
    (S : Finset (β → ZMod 2)) {k : ℕ} (hS : S.card = 2 ^ k) :
    (∑ x ∈ S, h x) / (2 ^ k : ℝ) ≤ topAvg h k := by
  have hmem : S ∈ Finset.univ.filter (fun T : Finset (β → ZMod 2) => T.card = 2 ^ k) := by
    simp [hS]
  have hne : (Finset.univ.filter (fun T : Finset (β → ZMod 2) => T.card = 2 ^ k)).Nonempty :=
    ⟨S, hmem⟩
  unfold topAvg
  simp only [hne, ↓reduceDIte]
  exact div_le_div_of_nonneg_right (Finset.le_sup' (fun T => ∑ x ∈ T, h x) hmem) (by positivity)

theorem topAvg_le {β : Type*} [Fintype β] (h : (β → ZMod 2) → ℝ) (k : ℕ) {c : ℝ}
    (hc : 0 ≤ c) (hb : ∀ S : Finset (β → ZMod 2), S.card = 2 ^ k → (∑ x ∈ S, h x) / (2 ^ k : ℝ) ≤ c) :
    topAvg h k ≤ c := by
  unfold topAvg
  split_ifs with hne
  · rw [div_le_iff₀ (by positivity)]
    refine Finset.sup'_le hne _ fun S hS => ?_
    have hcard : S.card = 2 ^ k := (Finset.mem_filter.mp hS).2
    exact (div_le_iff₀ (by positivity)).mp (hb S hcard)
  · exact hc

/-- Legendre-Fenchel factor `Ψ_B(h) = max_{0 ≤ k ≤ |β|} topAvg h k / B^k`. -/
def lfFactor {β : Type*} [Fintype β] (B : ℝ) (h : (β → ZMod 2) → ℝ) : ℝ :=
  (Finset.range (Fintype.card β + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun k => topAvg h k / B ^ k)

theorem topAvg_div_le_lfFactor {β : Type*} [Fintype β] {B : ℝ} (h : (β → ZMod 2) → ℝ)
    {k : ℕ} (hk : k ≤ Fintype.card β) :
    topAvg h k / B ^ k ≤ lfFactor B h :=
  Finset.le_sup' (fun j => topAvg h j / B ^ j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

theorem lfFactor_nonneg {β : Type*} [Fintype β] {B : ℝ} (hB : 0 < B)
    (h : (β → ZMod 2) → ℝ) (hh : ∀ x, 0 ≤ h x) : 0 ≤ lfFactor B h := by
  refine le_trans ?_ (topAvg_div_le_lfFactor (B := B) h (Nat.zero_le _))
  refine div_nonneg ?_ (by positivity)
  have h1 : (∑ x ∈ ({0} : Finset (β → ZMod 2)), h x) / (2 ^ 0 : ℝ) ≤ topAvg h 0 :=
    sum_le_topAvg h {0} (by simp)
  exact le_trans (by simp [hh 0]) h1

/-- **Coset block-echelon Legendre-Fenchel theorem** for any `ZMod 2`-submodule
`W ≤ (∀ i : α, β i → ZMod 2)` supported on `s : Finset α` (using `subFinset` for instant elaboration). -/
theorem coset_block_bound {α : Type*} [Fintype α] [DecidableEq α] {β : α → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (s : Finset α)
    (W : Submodule (ZMod 2) (∀ i : α, β i → ZMod 2))
    (hsupp : ∀ ξ ∈ W, ∀ i, i ∉ s → ξ i = 0)
    (u : ∀ i : α, β i → ZMod 2)
    (h : ∀ i, (β i → ZMod 2) → ℝ) (hh : ∀ i x, 0 ≤ h i x)
    {B : ℝ} (hB : 0 < B) :
    (1 / (2 ^ Module.finrank (ZMod 2) W : ℝ)) *
        ∑ ξ ∈ subFinset W, ∏ i ∈ s, h i (u i + ξ i) ≤
      B ^ Module.finrank (ZMod 2) W * ∏ i ∈ s, lfFactor B (h i) := by
  induction s using Finset.induction_on generalizing W u with
  | empty =>
    have hzero : ∀ ξ ∈ W, ξ = 0 := fun ξ hξ => funext fun i => hsupp ξ hξ i (Finset.notMem_empty i)
    have hWbot : W = ⊥ := le_antisymm (fun ξ hξ => (hzero ξ hξ).symm ▸ (⊥ : Submodule _ _).zero_mem) bot_le
    subst hWbot
    have hdim : Module.finrank (ZMod 2) (⊥ : Submodule (ZMod 2) (∀ i : α, β i → ZMod 2)) = 0 :=
      finrank_bot _ _
    have hcard : (subFinset (⊥ : Submodule (ZMod 2) (∀ i : α, β i → ZMod 2))).card = 1 := by
      rw [card_subFinset, hdim, pow_zero]
    simp only [Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one, hdim, pow_zero,
      hcard, Nat.cast_one, div_one, le_refl]
  | @insert a t ha ih =>
    let π : W →ₗ[ZMod 2] (β a → ZMod 2) :=
      { toFun := fun ξ => ξ.val a
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let R := LinearMap.range π
    let K : Submodule (ZMod 2) (∀ i : α, β i → ZMod 2) := (LinearMap.ker π).map W.subtype
    have hK_mem : ∀ ξ, ξ ∈ K ↔ ξ ∈ W ∧ ξ a = 0 := by
      intro ξ
      simp only [K, Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, π,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun ⟨w, hw, heq⟩ => heq ▸ ⟨w.property, hw⟩,
        fun ⟨hW, ha0⟩ => ⟨⟨ξ, hW⟩, ha0, rfl⟩⟩
    have hK_supp : ∀ ξ ∈ K, ∀ i, i ∉ t → ξ i = 0 := by
      intro ξ hξ i hit
      obtain ⟨hW, ha0⟩ := (hK_mem ξ).mp hξ
      by_cases hia : i = a
      · subst hia; exact ha0
      · exact hsupp ξ hW i (by simp [hia, hit])
    have hdimK : Module.finrank (ZMod 2) (LinearMap.ker π) = Module.finrank (ZMod 2) K :=
      (Submodule.equivMapOfInjective W.subtype Subtype.val_injective (LinearMap.ker π)).finrank_eq
    have hdimW : Module.finrank (ZMod 2) R + Module.finrank (ZMod 2) K =
        Module.finrank (ZMod 2) W := by
      rw [← hdimK]
      exact LinearMap.finrank_range_add_finrank_ker π
    -- Pick a section σ : (β a → ZMod 2) → (∀ i, β i → ZMod 2) for R
    have hsec : ∀ r : β a → ZMod 2, r ∈ R → ∃ w ∈ W, w a = r := by
      intro r hr
      rcases hr with ⟨w, rfl⟩
      exact ⟨w.val, w.property, rfl⟩
    let σ : (β a → ZMod 2) → (∀ i : α, β i → ZMod 2) :=
      fun r => if hr : r ∈ R then (hsec r hr).choose else 0
    have hσW : ∀ r ∈ R, σ r ∈ W := fun r hr => by
      simp only [σ, hr, ↓reduceDIte]; exact (hsec r hr).choose_spec.1
    have hσa : ∀ r ∈ R, σ r a = r := fun r hr => by
      simp only [σ, hr, ↓reduceDIte]; exact (hsec r hr).choose_spec.2
    -- Partition `subFinset W` via `(r, κ) ∈ subFinset R × subFinset K ↦ σ r + κ`
    have hsum :
        (∑ ξ ∈ subFinset W, ∏ i ∈ insert a t, h i (u i + ξ i)) =
        ∑ r ∈ subFinset R, h a (u a + r) *
          ∑ κ ∈ subFinset K, ∏ i ∈ t, h i ((u + σ r) i + κ i) := by
      have hbij :
          (∑ ξ ∈ subFinset W, ∏ i ∈ insert a t, h i (u i + ξ i)) =
          ∑ p ∈ (subFinset R ×ˢ subFinset K), ∏ i ∈ insert a t, h i (u i + (σ p.1 + p.2) i) := by
        refine (Finset.sum_bij (fun p _ => σ p.1 + p.2) ?_ ?_ ?_ ?_).symm
        · intro ⟨r, κ⟩ hp
          rcases Finset.mem_product.mp hp with ⟨hr, hκ⟩
          exact mem_subFinset.mpr (W.add_mem (hσW r (mem_subFinset.mp hr)) ((hK_mem κ).mp (mem_subFinset.mp hκ)).1)
        · intro ⟨r₁, κ₁⟩ hp₁ ⟨r₂, κ₂⟩ hp₂ heq
          rcases Finset.mem_product.mp hp₁ with ⟨hr₁, hκ₁⟩
          rcases Finset.mem_product.mp hp₂ with ⟨hr₂, hκ₂⟩
          have hr : r₁ = r₂ := by
            have ha1 := congrFun heq a
            simp only [Pi.add_apply, hσa r₁ (mem_subFinset.mp hr₁), hσa r₂ (mem_subFinset.mp hr₂),
              ((hK_mem κ₁).mp (mem_subFinset.mp hκ₁)).2, ((hK_mem κ₂).mp (mem_subFinset.mp hκ₂)).2,
              add_zero] at ha1
            exact ha1
          subst hr
          exact Prod.ext rfl (add_left_cancel heq)
        · intro ξ hξ
          have hξW : ξ ∈ W := mem_subFinset.mp hξ
          have hrR : ξ a ∈ R := ⟨⟨ξ, hξW⟩, rfl⟩
          have hκK : ξ - σ (ξ a) ∈ K := (hK_mem _).mpr ⟨W.sub_mem hξW (hσW _ hrR), by
            simp only [Pi.sub_apply, hσa _ hrR, sub_self]⟩
          exact ⟨(ξ a, ξ - σ (ξ a)), Finset.mem_product.mpr ⟨mem_subFinset.mpr hrR, mem_subFinset.mpr hκK⟩,
            add_sub_cancel _ _⟩
        · intro _ _; rfl
      rw [hbij, Finset.sum_product]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ hκ => ?_
      rw [Finset.prod_insert ha]
      have ha_eq : (σ r + κ) a = r := by
        simp only [Pi.add_apply, hσa r (mem_subFinset.mp hr), ((hK_mem κ).mp (mem_subFinset.mp hκ)).2, add_zero]
      rw [ha_eq]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, add_assoc]
    have hpowW : (2 ^ Module.finrank (ZMod 2) W : ℝ) =
        (2 ^ Module.finrank (ZMod 2) R : ℝ) * (2 ^ Module.finrank (ZMod 2) K : ℝ) := by
      rw [← hdimW, pow_add]
    have hLHS :
        (1 / (2 ^ Module.finrank (ZMod 2) W : ℝ)) *
          ∑ ξ ∈ subFinset W, ∏ i ∈ insert a t, h i (u i + ξ i) =
        (1 / (2 ^ Module.finrank (ZMod 2) R : ℝ)) *
          ∑ r ∈ subFinset R, h a (u a + r) *
            ((1 / (2 ^ Module.finrank (ZMod 2) K : ℝ)) *
              ∑ κ ∈ subFinset K, ∏ i ∈ t, h i ((u + σ r) i + κ i)) := by
      rw [hsum, hpowW, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hLHS]
    have hstep1 :
        (1 / (2 ^ Module.finrank (ZMod 2) R : ℝ)) *
          ∑ r ∈ subFinset R, h a (u a + r) *
            ((1 / (2 ^ Module.finrank (ZMod 2) K : ℝ)) *
              ∑ κ ∈ subFinset K, ∏ i ∈ t, h i ((u + σ r) i + κ i)) ≤
        ((1 / (2 ^ Module.finrank (ZMod 2) R : ℝ)) * ∑ r ∈ subFinset R, h a (u a + r)) *
          (B ^ Module.finrank (ZMod 2) K * ∏ i ∈ t, lfFactor B (h i)) := by
      rw [mul_assoc, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Finset.sum_le_sum fun r _ => ?_
      exact mul_le_mul_of_nonneg_left (ih K hK_supp (u + σ r)) (hh a _)
    let kR := Module.finrank (ZMod 2) R
    have hkR_le : kR ≤ Fintype.card (β a) := by
      have h1 : Module.finrank (ZMod 2) R ≤ Module.finrank (ZMod 2) (β a → ZMod 2) :=
        Submodule.finrank_le R
      rwa [Module.finrank_pi] at h1
    let SR : Finset (β a → ZMod 2) := (subFinset R).image (fun r => u a + r)
    have hSR_card : SR.card = 2 ^ kR := by
      rw [Finset.card_image_of_injective _ (fun _ _ hEq => add_left_cancel hEq), card_subFinset]
    have houter : (1 / (2 ^ kR : ℝ)) * ∑ r ∈ subFinset R, h a (u a + r) ≤
        B ^ kR * lfFactor B (h a) := by
      have hsumSR : ∑ r ∈ subFinset R, h a (u a + r) = ∑ x ∈ SR, h a x :=
        (Finset.sum_image (f := h a) (fun _ _ _ _ hxy => add_left_cancel hxy)).symm
      rw [hsumSR, one_div_mul_eq_div]
      have h1 := sum_le_topAvg (h a) SR hSR_card
      have h2 := topAvg_div_le_lfFactor (B := B) (h a) hkR_le
      have h3 : topAvg (h a) kR ≤ B ^ kR * lfFactor B (h a) := by
        rwa [div_le_iff₀ (by positivity), mul_comm] at h2
      exact h1.trans h3
    refine hstep1.trans ?_
    have hprod_nn : 0 ≤ B ^ Module.finrank (ZMod 2) K * ∏ i ∈ t, lfFactor B (h i) :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => lfFactor_nonneg hB (h i) (hh i))
    refine (mul_le_mul_of_nonneg_right houter hprod_nn).trans ?_
    rw [Finset.prod_insert ha, ← hdimW, pow_add]
    exact le_of_eq (by ring)

/-- Full-space specialization of `coset_block_bound`. -/
theorem subspace_block_bound {α : Type*} [Fintype α] [DecidableEq α] {β : α → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (W : Submodule (ZMod 2) (∀ i : α, β i → ZMod 2))
    (h : ∀ i, (β i → ZMod 2) → ℝ) (hh : ∀ i x, 0 ≤ h i x)
    {B : ℝ} (hB : 0 < B) :
    (1 / (2 ^ Module.finrank (ZMod 2) W : ℝ)) * ∑ ξ ∈ subFinset W, ∏ i : α, h i (ξ i) ≤
      B ^ Module.finrank (ZMod 2) W * ∏ i : α, lfFactor B (h i) := by
  simpa only [Pi.zero_apply, zero_add] using
    coset_block_bound Finset.univ W (fun _ _ i hi => absurd (Finset.mem_univ i) hi) 0 h hh hB

/-- Product-measure Fourier identity on `(α × β) → ZMod 2`. -/
theorem product_fourier_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (V : Submodule (ZMod 2) ((α × β) → ZMod 2))
    (μ : α → (β → ZMod 2) → ℝ) :
    (∑ m : (α → (β → ZMod 2)), (∏ i : α, μ i (m i)) * flag ((fun p : α × β => m p.1 p.2) ∈ V)) =
      (1 / (2 ^ Module.finrank (ZMod 2) (orth V) : ℝ)) *
        ∑ ξ ∈ subFinset (orth V), ∏ i : α, (∑ z : β → ZMod 2, μ i z * chi (fun b => ξ (i, b)) z) := by
  have hchi_prod : ∀ (ξ : (α × β) → ZMod 2) (m : α → (β → ZMod 2)),
      chi ξ (fun p => m p.1 p.2) = ∏ i : α, chi (fun b => ξ (i, b)) (m i) := by
    intro ξ m
    have hdot : dot ξ (fun p => m p.1 p.2) = ∑ i : α, dot (fun b => ξ (i, b)) (m i) := by
      unfold dot
      exact Fintype.sum_prod_type _
    have haux : ∀ (s : Finset α) (g : α → ZMod 2),
        (if ∑ i ∈ s, g i = 0 then (1 : ℝ) else -1) = ∏ i ∈ s, (if g i = 0 then (1 : ℝ) else -1) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat iht =>
        rw [Finset.sum_insert hat, Finset.prod_insert hat, ← iht]
        exact sign_add (g a) (∑ i ∈ t, g i)
    unfold chi
    rw [hdot]
    exact haux Finset.univ _
  let cV : ℝ := 1 / (2 ^ Module.finrank (ZMod 2) (orth V) : ℝ)
  have hfm : ∀ m : (α → (β → ZMod 2)), flag ((fun p : α × β => m p.1 p.2) ∈ V) =
      cV * ∑ ξ ∈ subFinset (orth V), chi ξ (fun p => m p.1 p.2) :=
    fun m => fourier_mem V (fun p => m p.1 p.2)
  have hstep :
      (∑ m : (α → (β → ZMod 2)), (∏ i : α, μ i (m i)) * flag ((fun p : α × β => m p.1 p.2) ∈ V)) =
      cV * ∑ ξ ∈ subFinset (orth V),
        ∑ m : (α → (β → ZMod 2)), (∏ i : α, μ i (m i)) * chi ξ (fun p => m p.1 p.2) := by
    calc (∑ m : (α → (β → ZMod 2)), (∏ i : α, μ i (m i)) * flag ((fun p : α × β => m p.1 p.2) ∈ V))
        = ∑ m : (α → (β → ZMod 2)), ∑ ξ ∈ subFinset (orth V),
            cV * ((∏ i : α, μ i (m i)) * chi ξ (fun p => m p.1 p.2)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hfm m, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ => by ring
      _ = ∑ ξ ∈ subFinset (orth V), ∑ m : (α → (β → ZMod 2)),
            cV * ((∏ i : α, μ i (m i)) * chi ξ (fun p => m p.1 p.2)) :=
          Finset.sum_comm
      _ = cV * ∑ ξ ∈ subFinset (orth V),
            ∑ m : (α → (β → ZMod 2)), (∏ i : α, μ i (m i)) * chi ξ (fun p => m p.1 p.2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ => (Finset.mul_sum ..).symm
  rw [hstep]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have hprod :
      (∑ m : (α → (β → ZMod 2)), (∏ i : α, μ i (m i)) * chi ξ (fun p => m p.1 p.2)) =
      ∑ m : (α → (β → ZMod 2)), ∏ i : α, (μ i (m i) * chi (fun b => ξ (i, b)) (m i)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hchi_prod ξ m, ← Finset.prod_mul_distrib]
  rw [hprod]
  exact (Fintype.prod_sum (fun i z => μ i z * chi (fun b => ξ (i, b)) z)).symm

/-- Generic product-measure Fourier subspace bound on `(α × β) → ZMod 2`. -/
theorem product_subspace_fourier_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (V : Submodule (ZMod 2) ((α × β) → ZMod 2))
    (μ : α → (β → ZMod 2) → ℝ) :
    ∃ W : Submodule (ZMod 2) (α → (β → ZMod 2)),
      Fintype.card (α × β) - Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) W ∧
      (∑ m : (α → (β → ZMod 2)), (∏ i : α, μ i (m i)) * flag ((fun p : α × β => m p.1 p.2) ∈ V)) ≤
        (1 / (2 ^ Module.finrank (ZMod 2) W : ℝ)) *
          ∑ ξ ∈ subFinset W, ∏ i : α, |∑ z : β → ZMod 2, μ i z * chi (ξ i) z| := by
  let uncurry : ((α × β) → ZMod 2) ≃ₗ[ZMod 2] (α → (β → ZMod 2)) :=
    { toFun := fun f i b => f (i, b)
      invFun := fun f p => f p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let W := (orth V).map uncurry.toLinearMap
  have hdimW : Module.finrank (ZMod 2) (orth V) = Module.finrank (ZMod 2) W :=
    (uncurry.submoduleMap (orth V)).finrank_eq
  refine ⟨W, ?_, ?_⟩
  · rw [← hdimW]
    have hge := finrank_orth_ge V
    omega
  · rw [product_fourier_eq V μ]
    have habs :
        (1 / (2 ^ Module.finrank (ZMod 2) (orth V) : ℝ)) *
          ∑ ξ ∈ subFinset (orth V), ∏ i : α, (∑ z : β → ZMod 2, μ i z * chi (fun b => ξ (i, b)) z) ≤
        (1 / (2 ^ Module.finrank (ZMod 2) (orth V) : ℝ)) *
          ∑ ξ ∈ subFinset (orth V), ∏ i : α, |∑ z : β → ZMod 2, μ i z * chi (fun b => ξ (i, b)) z| := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Finset.sum_le_sum fun ξ _ => ?_
      rw [← Finset.abs_prod]
      exact le_abs_self _
    refine habs.trans_eq ?_
    rw [hdimW]
    congr 1
    refine Finset.sum_bij (fun ξ _ => uncurry ξ) ?_ ?_ ?_ ?_
    · intro ξ hξ
      exact mem_subFinset.mpr ⟨ξ, mem_subFinset.mp hξ, rfl⟩
    · intro ξ₁ _ ξ₂ _ h
      exact uncurry.injective h
    · intro η hη
      rcases mem_subFinset.mp hη with ⟨ξ, hξ, rfl⟩
      exact ⟨ξ, mem_subFinset.mpr hξ, rfl⟩
    · intro _ _; rfl

/-- Generic product-measure Fourier Legendre-Fenchel bound on `(α × β) → ZMod 2`. -/
theorem product_subspace_lf_bound {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (V : Submodule (ZMod 2) ((α × β) → ZMod 2))
    (μ : α → (β → ZMod 2) → ℝ)
    {B : ℝ} (hB0 : 0 < B) (hB1 : B ≤ 1)
    {d : ℕ} (hd : d ≤ Fintype.card (α × β) - Module.finrank (ZMod 2) V) :
    (∑ m : (α → (β → ZMod 2)), (∏ i : α, μ i (m i)) * flag ((fun p : α × β => m p.1 p.2) ∈ V)) ≤
      B ^ d *
        ∏ i : α, lfFactor B (fun ξ => |∑ z : β → ZMod 2, μ i z * chi ξ z|) := by
  rcases product_subspace_fourier_le V μ with ⟨W, hdimW, hle⟩
  refine hle.trans ?_
  have hsb := subspace_block_bound W
    (fun i ξ => |∑ z : β → ZMod 2, μ i z * chi ξ z|)
    (fun _ _ => abs_nonneg _) hB0
  refine hsb.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => lfFactor_nonneg hB0 _ (fun _ => abs_nonneg _))
  exact pow_le_pow_of_le_one hB0.le hB1 (hd.trans hdimW)

/-! ## Section 3: `Grouped.targets` as a `ZMod 2`-submodule of `Marks` -/

def flatMarks : Marks ≃ₗ[ZMod 2] (Suffix → (Fin 7 × Bool → ZMod 2)) where
  toFun m i p := m i p.1 p.2
  invFun m i r b := m i (r, b)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def bitMarks : Marks ≃ₗ[ZMod 2] ((Suffix × (Fin 7 × Bool)) → ZMod 2) where
  toFun m p := m p.1 p.2.1 p.2.2
  invFun m i r b := m (i, (r, b))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bitMarks_card : Fintype.card (Suffix × (Fin 7 × Bool)) = 5516 := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  decide

def targetSubmodule (w : Finset Op) (f : ℕ → Space) :
    Submodule (ZMod 2) ((Suffix × (Fin 7 × Bool)) → ZMod 2) :=
  Submodule.span (ZMod 2) ((w.image (fun e => bitMarks (label (f e.1) (f e.2))) : Finset _) : Set _)

theorem mem_targetSubmodule {w : Finset Op} {f : ℕ → Space} {m : Marks}
    (hm : m ∈ Grouped.targets w f) : bitMarks m ∈ targetSubmodule w f := by
  rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
  have hus : u ⊆ w := Finset.mem_powerset.mp hu
  rw [map_neg]
  apply Submodule.neg_mem
  unfold edgesum
  rw [map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, hus he, rfl⟩))

theorem finrank_targetSubmodule_le (w : Finset Op) (f : ℕ → Space) :
    Module.finrank (ZMod 2) (targetSubmodule w f) ≤ w.card := by
  let S : Finset ((Suffix × (Fin 7 × Bool)) → ZMod 2) :=
    w.image (fun e => bitMarks (label (f e.1) (f e.2)))
  have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (S : Set ((Suffix × (Fin 7 × Bool)) → ZMod 2))) ≤ S.card := by
    have hc := finrank_span_le_card (R := ZMod 2) (S : Set ((Suffix × (Fin 7 × Bool)) → ZMod 2))
    have htf : (S : Set ((Suffix × (Fin 7 × Bool)) → ZMod 2)).toFinset = S := by
      ext x
      simp
    rw [htf] at hc
    exact hc
  exact h1.trans Finset.card_image_le

/-- Master 394-word Fourier subspace bound for `Marks`. -/
theorem targets_fourier_le (w : Finset Op) (f : ℕ → Space)
    (μ : Suffix → (Fin 7 × Bool → ZMod 2) → ℝ)
    (hμ : ∀ i z, 0 ≤ μ i z) :
    ∃ W : Submodule (ZMod 2) (Suffix → (Fin 7 × Bool → ZMod 2)),
      5516 - w.card ≤ Module.finrank (ZMod 2) W ∧
      (∑ m : Marks, (∏ i : Suffix, μ i (flatMarks m i)) * flag (m ∈ Grouped.targets w f)) ≤
        (1 / (2 ^ Module.finrank (ZMod 2) W : ℝ)) *
          ∑ ξ ∈ subFinset W, ∏ i : Suffix, |∑ z : Fin 7 × Bool → ZMod 2, μ i z * chi (ξ i) z| := by
  let V := targetSubmodule w f
  rcases product_subspace_fourier_le V μ with ⟨W, hdimW, hle⟩
  refine ⟨W, ?_, ?_⟩
  · rw [bitMarks_card] at hdimW
    have h2 : Module.finrank (ZMod 2) V ≤ w.card := finrank_targetSubmodule_le w f
    omega
  · have h1 : (∑ m : Marks, (∏ i : Suffix, μ i (flatMarks m i)) * flag (m ∈ Grouped.targets w f)) ≤
        ∑ m : Marks, (∏ i : Suffix, μ i (flatMarks m i)) * flag (bitMarks m ∈ V) := by
      refine Finset.sum_le_sum fun m _ => ?_
      exact mul_le_mul_of_nonneg_left (monoFlag mem_targetSubmodule)
        (Finset.prod_nonneg fun i _ => hμ i _)
    refine h1.trans (le_trans (le_of_eq ?_) hle)
    exact Fintype.sum_equiv flatMarks.toEquiv _ _ fun _ => rfl

/-- Master 394-word Fourier Legendre-Fenchel theorem for `Marks`. -/
theorem targets_lf_bound (w : Finset Op) (f : ℕ → Space)
    (μ : Suffix → (Fin 7 × Bool → ZMod 2) → ℝ)
    (hμ : ∀ i z, 0 ≤ μ i z)
    {B : ℝ} (hB0 : 0 < B) (hB1 : B ≤ 1) :
    (∑ m : Marks, (∏ i : Suffix, μ i (flatMarks m i)) * flag (m ∈ Grouped.targets w f)) ≤
      B ^ (5516 - w.card) *
        ∏ i : Suffix, lfFactor B (fun ξ => |∑ z : Fin 7 × Bool → ZMod 2, μ i z * chi ξ z|) := by
  rcases targets_fourier_le w f μ hμ with ⟨W, hdimW, hle⟩
  refine hle.trans ?_
  have hsb := subspace_block_bound W
    (fun i ξ => |∑ z : Fin 7 × Bool → ZMod 2, μ i z * chi ξ z|)
    (fun _ _ => abs_nonneg _) hB0
  refine hsb.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => lfFactor_nonneg hB0 _ (fun _ => abs_nonneg _))
  exact pow_le_pow_of_le_one hB0.le hB1 hdimW

end SubspaceFourier

end Circuit.FringeWide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
