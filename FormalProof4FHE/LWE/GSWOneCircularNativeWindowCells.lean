import FormalProof4FHE.LWE.GSWOneCircularNativeDisclosureBlock

/-! # Averaging over adaptively selected pairs of mask rows and secret bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeWindow
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeRows (chosen chosen_card put outside insertRows insert_outside publicMask)
open NativeBlock (Apart)
open NativeMoment (integrate_sign image_covers)
open NativeSparse (Random)
open NativeLevel (Fit)
open NativeCube (Enough)
open LeftoverHash (binarySubsetSum)

/-! ## Averaging over adaptively selected paired rows and bits -/

section

variable (k : ℕ) {u : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "N" => dimension k
local notation "Cells" => Finset (Fin (dimension k))
local notation "Rows" => Fin (dimension k) → G
local notation "Scores" => (Fin (dimension k) → G) → G → Bits (dimension k) → ℝ
local notation "Choose" => (Fin (dimension k) → G) → G → Bits (dimension k) → Finset (Fin (dimension k))
local notation "Shape" u:arg => (Fin u ⊕ Fin (dimension k - u)) ≃ Fin (dimension k)

/-- The choice may use everything except the paired rows and bits
that it leaves free. The reported group element is fixed throughout. -/
def Stable (A : Choose) :=
  ∀ T z s T' s', (∀ i ∉ A T z s, T' i = T i) → Apart (A T z s) s s' → A T' z s' = A T z s

def Within (A : Choose) (π : Shape u) (T : Rows) (z : G) (y : Bits (N-u)) :=
  A T z (put π y (fun _ ↦ false)) = chosen π

omit [Fintype G] in
theorem same (A : Choose) (ha : Stable k A) (π : Shape u) (T : Rows) (z : G)
    (y : Bits (N-u)) (U : Fin u → G) (x : Bits u) :
    A (T + insertRows π U) z (put π y x) = chosen π ↔ Within k A π T z y := by
  constructor
  · intro h
    unfold Within
    refine (ha _ _ _ _ _ ?_ ?_).trans h
    · intro i hi
      rw [h] at hi
      rw [Pi.add_apply,insert_outside π U i hi,add_zero]
    intro i hi
    rw [h] at hi
    exact outside π _ _ _ i hi
  · intro h
    unfold Within at h
    refine (ha _ _ _ _ _ ?_ ?_).trans h
    · intro i hi
      rw [h] at hi
      rw [Pi.add_apply,insert_outside π U i hi,add_zero]
    intro i hi
    rw [h] at hi
    exact outside π _ _ _ i hi

theorem by_cell (A : Choose) (ha : Stable k A) (F : Scores)
    (h : ∀ {v : ℕ} (π : Shape v) T z y, Within k A π T z y →
      (𝔼 U, 𝔼 x, F (T+insertRows π U) z (put π y x)) ≤ 0) (I : Cells) :
    (𝔼 T, 𝔼 z, 𝔼 s, if A T z s = I then F T z s else 0) ≤ 0 := by
  obtain ⟨π,hπ⟩ := layout_subset k I rfl
  have he : chosen π = I := hπ
  rw [NativeRows.resample π]
  refine Finset.expect_le Finset.univ_nonempty (fun T _ ↦ ?_)
  refine Finset.expect_le Finset.univ_nonempty (fun z _ ↦ ?_)
  refine Finset.expect_le Finset.univ_nonempty (fun y _ ↦ ?_)
  have hi (U : Fin I.card → G) (x : Bits I.card) :
      A (T + insertRows π U) z (put π y x) = I ↔ Within k A π T z y :=
    by simpa only [he] using (same k A ha π T z y U x)
  by_cases hw : Within k A π T z y
  · simp only [hi,hw,ite_true]
    exact h π T z y hw
  simp only [hi,hw,ite_false,Finset.expect_const Finset.univ_nonempty,le_refl]

theorem combine_cells (A : Choose) (ha : Stable k A) (F : Scores)
    (h : ∀ {v : ℕ} (π : Shape v) T z y, Within k A π T z y →
      (𝔼 U, 𝔼 x, F (T+insertRows π U) z (put π y x)) ≤ 0) :
    (𝔼 T, 𝔼 z, 𝔼 s, F T z s) ≤ 0 := by
  have hh := Finset.sum_nonpos (s := Finset.univ) (fun I _ ↦ by_cell k A ha F h I)
  simpa only [← Finset.expect_sum_comm,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using hh

end

/-! ## A conditional projection bound with a varying choice of rows -/

section

variable (k : ℕ) {u : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Rows" => Fin (dimension k) → G
local notation "K" => (Fintype.card G : ℝ)
local notation "Scores" => (Fin (dimension k) → G) → G → Bits (dimension k) → ℝ
local notation "Choose" => (Fin (dimension k) → G) → G → Bits (dimension k) → Finset (Fin (dimension k))
local notation "Shape" u:arg => (Fin u ⊕ Fin (dimension k - u)) ≃ Fin (dimension k)
local notation "half" => (1/2:ℝ)^k

open NativeRows (Pass subset)
open NativeBias (deviation deviation_bound correlated independentMean sampleAt table_add)
open NativeCube (Representative Balanced deviation_balanced)
theorem restricted (π : Shape u) {r : ℕ}
    (f : G → ℝ) (hf : ∀ z, |f z| ≤ 1) (hb : Balanced r f)
    (W : Ks → ℝ) (hw : ∀ s, |W s| ≤ 1)
    (J : Scores) (T : Rows) (z : G) (y : Bits (N-u))
    (h : Pass r k (fun U x ↦ J (T + insertRows π U) z (put π y x))) :
    K * (𝔼 U : Fin u → G, 𝔼 x, sampleAt f (T+insertRows π U) z (put π y x) *
      W (put π y x) * J (T+insertRows π U) z (put π y x)) ≤ (1/2:ℝ)^k := by
  let V := fun x t ↦ f (z - binarySubsetSum T (put π y x) + t) * W (put π y x)
  have hv (x t) : |V x t| ≤ 1 := by
    unfold V
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw _)).trans (hf _)
  have hh (x) : Balanced r (V x) := by
    intro t
    unfold V
    rw [← Finset.expect_mul]
    simp only [← add_assoc,hb _,zero_mul]
  have he (U : Fin u → G) (x : Bits u) :
      sampleAt f (T+insertRows π U) z (put π y x) * W (put π y x) =
      V x (-binarySubsetSum U x) := by
    unfold sampleAt V
    rw [table_add,subset,sub_add_eq_sub_sub,sub_eq_add_neg _ (binarySubsetSum U x)]
  simp_rw [he]
  exact h V hv hh

theorem compare {r : ℕ} (D : G → G) (hD : Representative r D) (J : Scores)
    (A : Choose) (ha : Stable k A)
    (h : ∀ {v : ℕ} (π : Shape v) T z y, Within k A π T z y →
      Pass r k (fun U x ↦ J (T + insertRows π U) z (put π y x))) :
    (𝔼 s, |correlated D J s - independentMean J s|) ≤ half := by
  obtain ⟨W,hw,he⟩ := integrate_sign D J
  let F := fun T z s ↦ K * (sampleAt (deviation D) T z s * W s * J T z s) - half
  have hh : (𝔼 T, 𝔼 z, 𝔼 s, F T z s) ≤ 0 := by
    apply combine_cells k A ha F
    intro v π T z y hy
    simp only [F,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
      ← Finset.mul_expect,sub_nonpos]
    exact restricted k π (deviation D) (deviation_bound D) (deviation_balanced D hD)
      W hw J T z y (h π T z y hy)
  rw [he]
  simpa only [F,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
    ← Finset.mul_expect,sub_nonpos] using hh

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeWindow
