import FormalProof4FHE.LWE.GSWOneCircularStoredParityConditional
import FormalProof4FHE.LWE.GSWOneCircularReorderDiagonal

/-! # Public-bit security against observers of polynomial real communication rank -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Communication
open GSWStoredSecurityView GSWSampling GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Fixed.Circuit
open scoped Classical

variable (k : ℕ) (D : ViewObserver k)
local notation "V" => EuclideanSpace ℝ (Secret k)

noncomputable def sectionAt (x y : View k) :=
  Sketch.accept (D (Splice.join k x y))

noncomputable def space :=
  Submodule.span ℝ (Set.range (sectionAt k D))

noncomputable def response : (View k → ℝ) →ₗ[ℝ] V where
  toFun F := WithLp.toLp 2 (fun s ↦ Conditional.mean k (fun y ↦ F (PublicBit.change k (Conditional.draw k s y))) -
    Conditional.mean k (fun y ↦ F (Conditional.draw k s y)))
  map_add' F G := by
    ext s
    simp only [Pi.add_apply,PiLp.add_apply,Conditional.mean,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' a F := by
    ext s
    simp only [Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,
      Conditional.mean,mul_sub,Finset.mul_sum]
    simp_rw [mul_left_comm a]

theorem response_eq (x : View k) :
    response k (sectionAt k D x) = WithLp.toLp 2 (Conditional.row k D x) := by
  ext s
  simp only [response,LinearMap.coe_mk,AddHom.coe_mk,PiLp.toLp_apply,
    sectionAt,Conditional.row,Conditional.payoff,PublicBit.changed,Function.comp_apply,Conditional.draw,Splice.change]
  simp only [PublicBit.change,IntervalCover.Circuit.Gates.Decode.unpack,
    readView_storeTranscript]

noncomputable def imageSpace := (space k D).map (response k)

theorem mem (x : View k) : WithLp.toLp 2 (Conditional.row k D x) ∈ imageSpace k D :=
  ⟨_,Submodule.subset_span (Set.mem_range_self x),response_eq k D x⟩

theorem dimension_le :
    Module.finrank ℝ (imageSpace k D) ≤ Module.finrank ℝ (space k D) := by
  let _ : Fintype (View k) := Fintype.ofEquiv _
    (encoding (native k) (dimension k) (publicSamples k)).symm
  exact Submodule.finrank_map_le _ _

theorem bound {b : ℝ} (h : ∀ x, (𝔼 s, (Conditional.row k D x s)^2) ≤ b)
    (pick : Secret k → View k) :
    |𝔼 s, Conditional.row k D (pick s) s| ≤
      Real.sqrt ((Module.finrank ℝ (imageSpace k D) : ℝ) * b) := by
  let X := fun s ↦ (WithLp.toLp 2 (Conditional.row k D (pick s)) : V)
  let L := imageSpace k D
  have hx (s : Secret k) : Diagonal.project L (X s) = X s :=
    congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨_,mem k D (pick s)⟩ : L))
  have ha := Diagonal.average (fun _ : Unit ↦ L) (fun _ ↦ X)
  simp only [hx,Finset.expect_const Finset.univ_nonempty] at ha
  refine (Finset.abs_expect_le _ _).trans (Real.le_sqrt_of_sq_le (ha.trans ?_))
  exact mul_le_mul_of_nonneg_left
    (Finset.expect_le Finset.univ_nonempty fun s _ ↦ h (pick s)) (Nat.cast_nonneg _)

theorem finite {b : ℝ} (h : ∀ x, (𝔼 s, (Conditional.row k D x s)^2) ≤ b) :
    PublicBit.gap k D ≤ Real.sqrt ((Module.finrank ℝ (imageSpace k D) : ℝ) * b) := by
  rw [Conditional.diagonal]
  let c := Real.sqrt ((Module.finrank ℝ (imageSpace k D) : ℝ) * b)
  change _ ≤ c
  conv_rhs => rw [← Conditional.constant k c]
  simp only [Conditional.mean,Finset.expect_sum_comm,← Finset.mul_expect]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  have hn : 0 ≤ Conditional.weight k x := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (bound k D h (fun s ↦ Conditional.draw k s x)) hn

variable (O : ∀ j, ViewObserver j) {P : Polynomial ℕ} (Q : Polynomial ℕ)

theorem projected (hl : Hard dimension) (ho : Small O P)
    (hr : ∀ j, Module.finrank ℝ (imageSpace j (O j)) ≤ Q.eval j) :
    negligible (fun j ↦ ENNReal.ofReal (PublicBit.gap j (O j))) := by
  obtain ⟨b,hb,h⟩ := Conditional.uniform P hl
  refine negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (finite j (O j) (h j _ (ho j)))) ?_
  refine SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _) ?_
  refine negligible_of_le ?_ (negligible_polynomial_mul hb Q)
  intro j
  by_cases hn : 0 ≤ (Module.finrank ℝ (imageSpace j (O j)) : ℝ) * b j
  · rw [Real.sq_sqrt hn,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    exact mul_le_mul_left (Nat.cast_le.mpr (hr j)) _
  · simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hn)]

theorem low_rank (hl : Hard dimension) (ho : Small O P)
    (hr : ∀ j, Module.finrank ℝ (space j (O j)) ≤ Q.eval j) :
    negligible (fun j ↦ ENNReal.ofReal (PublicBit.gap j (O j))) :=
  projected O Q hl ho fun j ↦ (dimension_le j _).trans (hr j)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Communication
