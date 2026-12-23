import FormalProof4FHE.LWE.GSWOneCircularStoredParityCommunication

/-! # Removing projections of polynomial expected dimension from the circular game -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Trace
open GSWStoredSecurityView GSWSampling GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Fixed.Circuit
open scoped Classical

variable (k : ℕ) (D : ViewObserver k)
local notation "V" => EuclideanSpace ℝ (Secret k)

open Diagonal (project)
local notation "avg" => Conditional.mean k
local notation "wt" => Conditional.weight k

abbrev Spaces (j : ℕ) := Batch j → Submodule ℝ (EuclideanSpace ℝ (Secret j))

noncomputable def vector (x : Batch k) (s : Secret k) : V :=
  WithLp.toLp 2 (Conditional.row k D (Conditional.draw k s x))

variable (L : Spaces k)

noncomputable def size := avg (fun x ↦ (Module.finrank ℝ (L x) : ℝ))

noncomputable def part (x : Batch k) :=
  𝔼 s, project (L x) (vector k D x s) s

noncomputable def rest :=
  |avg (fun x ↦ 𝔼 s, (vector k D x s s - project (L x) (vector k D x s) s))|

theorem point (x : Batch k) {b : ℝ}
    (h : ∀ v, (𝔼 s, (Conditional.row k D v s)^2) ≤ b) :
    (part k D L x)^2 ≤ (Module.finrank ℝ (L x) : ℝ) * b := by
  have ha := Diagonal.average (fun _ : Unit ↦ L x) (fun _ ↦ vector k D x)
  simp only [Finset.expect_const Finset.univ_nonempty] at ha
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_expect_le _ _) 2).trans (ha.trans ?_)
  exact mul_le_mul_of_nonneg_left
    (Finset.expect_le Finset.univ_nonempty fun s _ ↦ h (Conditional.draw k s x)) (Nat.cast_nonneg _)

theorem mono {F G : Batch k → ℝ} (h : ∀ x, F x ≤ G x) : avg F ≤ avg G :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x)
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

theorem square (F : Batch k → ℝ) : (avg F)^2 ≤ avg (fun x ↦ (F x)^2) := by
  let c := avg F
  have h := mono k (F := fun x ↦ 2 * c * F x - c^2) (G := fun x ↦ F x ^ 2)
    (fun x ↦ by nlinarith [sq_nonneg (F x - c)])
  have hc := Conditional.constant k (c^2)
  have he : avg (fun x ↦ 2*c*F x - c^2) = 2*c*avg F - c^2 := by
    conv_rhs => rhs; rw [← hc]
    simp only [Conditional.mean,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    simp_rw [mul_left_comm (2*c)]
  rw [he] at h
  unfold c at h
  linarith

theorem estimate {b : ℝ} (h : ∀ v, (𝔼 s, (Conditional.row k D v s)^2) ≤ b) :
    (avg (part k D L))^2 ≤ size k L * b := by
  refine (square k _).trans ((mono k (fun x ↦ point k D L x h)).trans_eq ?_)
  simp only [size,Conditional.mean,Finset.sum_mul,mul_assoc]

theorem comparison :
    |PublicBit.gap k D - rest k D L| ≤ |avg (part k D L)| := by
  rw [Conditional.diagonal]
  have ht : rest k D L =
      |(𝔼 s, avg (fun x ↦ Conditional.row k D (Conditional.draw k s x) s)) - avg (part k D L)| := by
    simp only [rest,part,Conditional.mean,Finset.expect_sum_comm,← Finset.mul_expect,
      Finset.expect_sub_distrib,mul_sub,Finset.sum_sub_distrib]
    rfl
  rw [ht]
  exact (abs_abs_sub_abs_le _ _).trans_eq (by rw [sub_sub_cancel])

variable (O : ∀ j, ViewObserver j) (W : ∀ j, Spaces j) {P : Polynomial ℕ} (Q : Polynomial ℕ)

theorem decay (hl : Hard dimension) (ho : Small O P)
    (hw : ∀ j, size j (W j) ≤ ((Q.eval j : ℕ) : ℝ)) :
    negligible (fun j ↦ ENNReal.ofReal |Conditional.mean j (part j (O j) (W j))|) := by
  obtain ⟨b,hb,h⟩ := Conditional.uniform P hl
  refine SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _) ?_
  refine negligible_of_le ?_ (negligible_polynomial_mul hb Q)
  intro j
  rw [sq_abs,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hn : 0 ≤ b j := (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _).trans
    (h j _ (ho j) (Conditional.draw j (Swap.fallback j) 0))
  exact (estimate j (O j) (W j) (h j _ (ho j))).trans
    (mul_le_mul_of_nonneg_right (hw j) hn)

theorem equivalent (hl : Hard dimension) (ho : Small O P)
    (hw : ∀ j, size j (W j) ≤ ((Q.eval j : ℕ) : ℝ)) :
    negligible (fun j ↦ ENNReal.ofReal (PublicBit.gap j (O j))) ↔
      negligible (fun j ↦ ENNReal.ofReal (rest j (O j) (W j))) := by
  have hd := decay O W Q hl ho hw
  constructor
  · intro hh
    refine negligible_of_le ?_ (negligible_ofReal_add hh hd)
    intro j
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (comparison j (O j) (W j))).1]
  · intro hh
    refine negligible_of_le ?_ (negligible_ofReal_add hh hd)
    intro j
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (comparison j (O j) (W j))).2]

noncomputable def rows (x : Batch k) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range (vector k D x))

theorem exhausted : rest k D (rows k D) = 0 := by
  have he (x : Batch k) (s : Secret k) :
      project (rows k D x) (vector k D x s) = vector k D x s :=
    congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨_,Submodule.subset_span (Set.mem_range_self s)⟩ : rows k D x))
  simp only [rest,he,sub_self,Finset.expect_const Finset.univ_nonempty,Conditional.constant,abs_zero]

theorem low_average (hl : Hard dimension) (ho : Small O P)
    (hr : ∀ j, size j (rows j (O j)) ≤ ((Q.eval j : ℕ) : ℝ)) :
    negligible (fun j ↦ ENNReal.ofReal (PublicBit.gap j (O j))) := by
  apply (equivalent O (fun j ↦ rows j (O j)) Q hl ho hr).mpr
  simp only [exhausted,ENNReal.ofReal_zero]
  exact negligible_zero

def Residual : Prop :=
  ∀ (B : Polynomial ℕ) (A : ∀ j, ViewObserver j), Small A B →
    ∃ (R : Polynomial ℕ) (T : ∀ j, Spaces j),
      (∀ j, size j (T j) ≤ ((R.eval j : ℕ) : ℝ)) ∧
        negligible (fun j ↦ ENNReal.ofReal (rest j (A j) (T j)))

theorem circular_iff (hl : Hard dimension) : Circular ↔ Residual := by
  rw [PublicBit.circular_iff hl]
  constructor
  · intro hh B A ha
    let T : ∀ j, Spaces j := fun _ _ ↦ ⊥
    have ht (j : ℕ) : size j (T j) ≤ (((0 : Polynomial ℕ).eval j : ℕ) : ℝ) := by
      simp [size,T,Conditional.constant]
    exact ⟨0,T,ht,(equivalent A T 0 hl ha ht).mp (hh B A ha)⟩
  · intro hh B A ha
    obtain ⟨R,T,ht,h⟩ := hh B A ha
    exact (equivalent A T R hl ha ht).mpr h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Trace
