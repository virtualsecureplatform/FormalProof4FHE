import FormalProof4FHE.LWE.GSWOneCircularTableMomentSecond

/-! # Conditional and ordinary table privacy are equivalent -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TableMoment
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux index)
open IntervalTriangle (Table signals)

open FirstParity (given guess)
open NativeDiagonal (probe)
open TableParity (Near dist)

/-! ## Absolute differences before averaging the secret -/

section

variable {k d n : ℕ}
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "W" => width k
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "Tests" => Bits d → BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "half" => (1/2:ℝ)
local notation "twice" => 2 * ((width k:ℕ):ℝ)
variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

theorem conditional (s : Ks) (F : Test) :
    score (given χ Z s) F - score ideal F =
      -(twice) * probe s (fun x ↦ score (given χ Z s) (TableParity.test F x) - half) := by
  have h : (W:ℝ) ≠ 0 := by unfold width scale; positivity
  rw [probe,Finset.mul_expect]
  symm
  refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const Finset.univ_nonempty _)
  intro x _
  rw [TableParity.centred,NativeDiagonal.signs,FirstParity.sign]
  split <;> field_simp <;> ring!

theorem translated (s : Ks) (F : Test) (z : Ys) :
    score (given χ Z s) F - score (given χ Z s) (fun X ↦ F (X+(0,z))) =
      -(twice) * probe s (fun x ↦ score (given χ Z s) (guess z F 1 x) - half) := by
  have h : (W:ℝ) ≠ 0 := by unfold width scale; positivity
  have he : (FirstParity.offset z 0 : Tr) = 0 := Prod.ext rfl (by simp [FirstParity.offset])
  have ho : (FirstParity.offset z 1 : Tr) = (0,z) := by simp [FirstParity.offset]
  rw [probe,Finset.mul_expect]
  symm
  refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const Finset.univ_nonempty _)
  intro x _
  rw [FirstParity.average,FirstParity.profile,FirstParity.profile,he,ho,
    NativeDiagonal.signs,FirstParity.sign]
  simp only [add_zero]
  split <;> field_simp <;> ring!

theorem square (F : Tests) (f : Ks → ℝ)
    (hf : ∀ s, f s = -(twice) * probe s (fun x ↦ score (given χ Z s) (F x) - half)) :
    (𝔼 s, (f s)^2) ≤ (twice)^2 * second (given χ Z) F := by
  simp only [hf,mul_pow,neg_sq,← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (expectation_sq _ _) (by positivity)

noncomputable def mean (F : Test) :=
  𝔼 s, |score (given χ Z s) F - score ideal F|

noncomputable def shift (F : Test) (z : Ys) :=
  𝔼 s, |score (given χ Z s) F - score (given χ Z s) (fun X ↦ F (X+(0,z)))|

theorem abs_sq (F : Tests) (f : Ks → ℝ)
    (hf : ∀ s, f s = -(twice) * probe s (fun x ↦ score (given χ Z s) (F x) - half)) :
    (𝔼 s, |f s|)^2 ≤ (twice)^2 * second (given χ Z) F := by
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  simp only [sq_abs]
  exact square χ Z F f hf

theorem mean_sq (F : Test) :
    (mean χ Z F)^2 ≤ (twice)^2 * second (given χ Z) (TableParity.test F) :=
  abs_sq χ Z _ _ (fun s ↦ conditional χ Z s F)

theorem shift_sq (F : Test) (z : Ys) :
    (shift χ Z F z)^2 ≤ (twice)^2 * second (given χ Z) (guess z F 1) :=
  abs_sq χ Z _ _ (fun s ↦ translated χ Z s F z)

def gateBound (d n W₀ a : ℕ) :=
  FirstMask.gates d n W₀
    (FirstMask.gates d n W₀ a + FirstMask.gates d n W₀ a + 1)

noncomputable def bound (k d : ℕ) (δ : ℝ) :=
  (2 * (↑(width k):ℝ))^2 * ((1/4:ℝ)/(Fintype.card (Bits d):ℝ) + 2 * (2*(↑(width k):ℝ)*δ))

theorem mean_bound {a : ℕ} {δ : ℝ} (hn : Near χ Z (gateBound d n W a) δ)
    (F : Test) (hf : Mixture S F a) : (mean χ Z F)^2 ≤ bound k d δ := by
  exact (mean_sq χ Z F).trans (mul_le_mul_of_nonneg_left
    (small χ Z hn _ (TableParity.pinned hf)) (sq_nonneg _))

theorem shifted {a : ℕ} {δ : ℝ} (hn : Near χ Z (gateBound d n W a) δ)
    (F : Test) (hf : Mixture S F a) (z : Ys) : (shift χ Z F z)^2 ≤ bound k d δ := by
  have hh := TableParity.pin (D := guess z F 1) (FirstParity.guess_cost z hf 1)
  exact (shift_sq χ Z F z).trans (mul_le_mul_of_nonneg_left
    (small χ Z hn _ hh) (sq_nonneg _))

theorem marginal (F : Test) : dist χ Z F ≤ mean χ Z F := by
  rw [TableParity.dist,FirstParity.marginal,
    ← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score ideal F),
    ← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

end

/-! ## Conditional privacy for polynomial circuits -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

section
local notation "price" => (2*(Polynomial.X+1)^2 : Polynomial ℕ)
local notation "cost" j:arg => (2*(width j:ℝ))

theorem factor_le {j i : ℕ} (hj : width j ≤ width i) :
    cost j ≤ ((Polynomial.eval i price : ℕ) : ℝ) := by
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_ofNat,Polynomial.eval_one,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (by norm_num)

theorem scale {J : ℕ → ℕ} (hj : ∀ i, width (J i) ≤ width i)
    {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hne : negligible (fun i ↦ ENNReal.ofReal (f i))) :
    negligible (fun i ↦ ENNReal.ofReal ((cost (J i))^2 * f i)) := by
  refine negligible_of_eventuallyLE (Eventually.of_forall fun i ↦ ?_) (scaled (price^2) hne)
  apply ENNReal.ofReal_le_ofReal
  rw [Polynomial.eval_pow,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (TableParity.cost_nn _).le (factor_le (hj i)) _) (hf i)

noncomputable def allowance (j d : ℕ) (δ : ℝ) :=
  (1/4:ℝ)/(Fintype.card (Bits d):ℝ) + 2 * (cost j * δ)

theorem positive (j d : ℕ) {δ : ℝ} (hd : 0 ≤ δ) : 0 ≤ allowance j d δ := by
  unfold allowance
  positivity

theorem tiny {J D : ℕ → ℕ} (hj : ∀ i, width (J i) ≤ width i)
    (hd : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^D i)))
    {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) (hn : ∀ i, 0 ≤ ε i) :
    negligible (fun i ↦ ENNReal.ofReal (allowance (J i) (D i) (ε i))) := by
  refine negligible_of_eventuallyLE (Eventually.of_forall fun i ↦ ?_)
    (negligible_ofReal_add hd (scaled 2 (scaled price he)))
  apply ENNReal.ofReal_le_ofReal
  unfold allowance
  refine add_le_add ?_ ?_
  · simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
      Nat.cast_ofNat,div_pow,one_pow]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (factor_le (hj i)) (hn i)) (by norm_num)

theorem small_bound {J D : ℕ → ℕ} (hj : ∀ i, width (J i) ≤ width i)
    (hd : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^D i)))
    {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) (hn : ∀ i, 0 ≤ ε i) :
    negligible (fun i ↦ ENNReal.ofReal (bound (J i) (D i) (ε i))) :=
  scale hj (fun i ↦ positive _ _ (hn i)) (tiny hj hd he hn)

theorem root {f b : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hs : ∀ᶠ i in atTop, (f i)^2 ≤ b i)
    (hb : negligible (fun i ↦ ENNReal.ofReal (b i))) :
    negligible (fun i ↦ ENNReal.ofReal (f i)) := by
  refine SearchFiber.decay_of_square f hf (negligible_of_eventuallyLE ?_ hb)
  filter_upwards [hs] with i hi using ENNReal.ofReal_le_ofReal hi

end

section

open TableParity (Tags Private)
local notation "χ" i:arg => narrow (index i)
local notation "Ks" i:arg => Bits (aux i)

def Conditional (Z : Tags) := ∀ (P : Polynomial ℕ) (F : ∀ i, Table i → ProbComp Bool),
  (∀ i, Mixture (signals i) (F i) (P.eval i)) →
    negligible (fun i ↦ ENNReal.ofReal (mean (χ i) (Z i) (F i)))

/-- Each public subset may have its own circuit of the same size bound. -/
def Robust (Z : Tags) := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ i, 0 ≤ δ i ∧ ∀ F : Ks i → Table i → ProbComp Bool,
      (∀ x, Mixture (signals i) (F x) (P.eval i)) →
        second (given (χ i) (Z i)) F ≤ δ i

theorem robust {Z : Tags} (hp : Private Z) : Robust Z := by
  intro P
  obtain ⟨ε,he,hn⟩ := TableParity.simultaneous hp (P+P+1)
  refine ⟨_,tiny (fun i ↦ (IntervalTriangle.widths i).2.2)
    TableParity.decay he (fun i ↦ (hn i).1),fun i ↦ ⟨positive _ _ (hn i).1,?_⟩⟩
  intro F hf
  have hi := (hn i).2
  simp only [Polynomial.eval_add,Polynomial.eval_one] at hi
  exact small _ _ hi F hf

theorem lift {Z : Tags} (hr : Robust Z) : Conditional Z := by
  intro P F hf
  obtain ⟨δ,he,hn⟩ := hr (FirstMask.budget P)
  refine root (fun i ↦ Finset.expect_nonneg fun s _ ↦ abs_nonneg _)
    (Eventually.of_forall fun i ↦ ?_) (scale (fun i ↦ (IntervalTriangle.widths i).2.2)
      (fun i ↦ (hn i).1) he)
  refine (mean_sq _ _ _).trans (mul_le_mul_of_nonneg_left
    ((hn i).2 _ fun x ↦ ?_) (sq_nonneg _))
  exact IntervalCover.Circuit.Gates.Decode.budget (TableParity.pinned (hf i) x)
    (FirstMask.bound i P)

theorem forget {Z : Tags} (hp : Conditional Z) : Private Z := by
  intro P F hf
  refine negligible_of_eventuallyLE (Eventually.of_forall fun i ↦ ?_) (hp P F hf)
  exact ENNReal.ofReal_le_ofReal (marginal _ _ _)

theorem private_iff (Z : Tags) : Private Z ↔ Conditional Z :=
  ⟨fun h ↦ lift (robust h),forget⟩

theorem robust_iff (Z : Tags) : Private Z ↔ Robust Z :=
  ⟨robust,fun h ↦ forget (lift h)⟩

theorem ordinary (hl : OuterLWE.Secure index aux) : Robust 0 :=
  robust (TableParity.ordinary hl)

theorem triangle : IntervalTriangle.Private ↔ Robust IntervalOrdinary.correction :=
  robust_iff _

end

end

end FormalProof4FHE.LWE.GSWOneCircular.TableMoment
