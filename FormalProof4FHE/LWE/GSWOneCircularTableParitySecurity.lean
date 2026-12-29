import FormalProof4FHE.LWE.GSWOneCircularTableParityAverage

/-! # Parity and table privacy for arbitrary response corrections -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TableParity
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table signals)
open Tangent.Twin (fixed)

open NativeMeasure (parity)

open FirstParity (given success correctly)

/-! ## A parity bound including arbitrary fixed nonempty subsets -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "W" => width k
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "Pub" => Bits d → BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "fee" a:arg => FirstMask.gates d n (width k) a

noncomputable def atSubset (χ : ProbComp R) (Z : Tag) (x : Ks) (F : Test) :=
  |(𝔼 s, correctly (given χ Z s) F (parity x s)) - 1/2|

theorem at_subset (χ : ProbComp R) (Z : Tag) {a : ℕ} {δ : ℝ}
    (hn : Near χ Z (fee a) δ) (x : Ks) (hx : NativeMeasure.Active x)
    (F : Test) (hf : Mixture S F a) : atSubset χ Z x F ≤ 2*(W:ℝ)*δ := by
  have he : (𝔼 s, correctly ideal F (parity x s)) = 1/2 := by
    rw [NativeMeasure.parity_fair x hx (correctly ideal F)]
    simp [FirstParity.correct_eq]
  rw [atSubset,← he,reverse,abs_mul,abs_of_pos (cost_nn k)]
  exact mul_le_mul_of_nonneg_left (hn _ (pinned hf x)) (cost_nn k).le

theorem blind (χ : ProbComp R) (Z : Tag) (x : Ks) (F : Test) : atSubset χ Z x F ≤ 1 := by
  have hv (s : Ks) : correctly (given χ Z s) F (parity x s) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq
      ENNReal.toReal_one⟩
  have he := Finset.univ_nonempty (α := Ks)
  rw [atSubset,abs_le]
  constructor
  · linarith [Finset.le_expect he (fun s _ ↦ (hv s).1)]
  linarith [Finset.expect_le he (fun s _ ↦ (hv s).2)]

theorem random (χ : ProbComp R) (Z : Tag) {a : ℕ} {δ : ℝ} (hd : 0 ≤ δ)
    (hn : Near χ Z (fee a) δ) (D : Pub) (hf : ∀ x, Mixture S (D x) a) :
    (𝔼 x, atSubset χ Z x (D x)) ≤ 2*(W:ℝ)*δ + (1/2:ℝ)^d := by
  let z : Ks := fun _ ↦ false
  have hh (x : Ks) : atSubset χ Z x (D x) ≤
      2*(W:ℝ)*δ + if x = z then 1 else 0 := by
    by_cases hx : x = z
    · rw [ite_eq_left hx]
      exact (blind _ _ _ _).trans (le_add_of_nonneg_left (by positivity))
    have ha : NativeMeasure.Active x := by
      by_contra h
      exact hx (funext fun i ↦ Bool.eq_false_iff.mpr (fun he ↦ h ⟨i,he⟩))
    rw [ite_eq_right hx,add_zero]
    exact at_subset χ Z hn x ha _ (hf x)
  refine (Finset.expect_le_expect fun x _ ↦ hh x).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    Fintype.expect_eq_sum_div_card]
  simp [Bits]

theorem to_parity (χ : ProbComp R) (Z : Tag) {a : ℕ} {δ : ℝ} (hd : 0 ≤ δ)
    (hn : Near χ Z (fee a) δ) : Hidden χ Z a (2*(W:ℝ)*δ + (1/2:ℝ)^d) := by
  intro D hf
  rw [bias,success]
  conv_lhs =>
    arg 1
    rhs
    rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty ((1:ℝ)/2)]
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (random χ Z hd hn D (pin hf))

theorem maximum (χ : ProbComp R) (Z : Tag) (a : ℕ) :
    ∃ F : Test, Mixture S F a ∧ Near χ Z a (dist χ Z F) := by
  let B := Finset.univ.filter (fun f : Tr → Bool ↦ Builds S {f} a)
  have hb : B.Nonempty :=
    ⟨fun _ ↦ false,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Builds.constant S false).budget (Nat.zero_le _)⟩⟩
  obtain ⟨f,hf,hm⟩ := Finset.exists_max_image B (fun g ↦ dist χ Z (fun X ↦ pure (g X))) hb
  refine ⟨fun X ↦ pure (f X),?_,?_⟩
  · exact ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ f,fun _ ↦ zero_le_one,
      by simp,fun _ ↦ (Finset.mem_filter.mp hf).2,by simp⟩
  intro F hF
  obtain ⟨g,hg,he⟩ := fix F hF (PackedTriangle.source χ Z) ideal
  exact he.trans (hm g (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩))

theorem near_le (χ : ProbComp R) (Z : Tag) {a a' : ℕ} {δ : ℝ} (ha : a ≤ a') (hn : Near χ Z a' δ) :
    Near χ Z a δ := by
  rintro F ⟨I,hI,p,f,hp,ht,hf,he⟩
  exact hn F ⟨I,hI,p,f,hp,ht,fun i ↦ (hf i).budget ha,he⟩

theorem hidden_le (χ : ProbComp R) (Z : Tag) {a a' : ℕ} {δ : ℝ} (ha : a ≤ a')
    (hn : Hidden χ Z a' δ) : Hidden χ Z a δ := by
  rintro D ⟨I,hI,p,f,hp,ht,hf,he⟩
  exact hn D ⟨I,hI,p,f,hp,ht,fun i ↦ (hf i).budget ha,he⟩

end

/-! ## From table security to all parities and back -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

abbrev Tags := ∀ k, Bits (aux k) → Fin ((aux k).choose 2) → ZMod (modulus (FreeSet.index k))
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "χ" i:arg => narrow (FreeSet.index i)
local notation "K" i:arg => Bits (aux i)
local notation "fee" i:arg a:arg =>
  FirstMask.gates (aux i) (Nat.choose (aux i) 2) (width (FreeSet.index i)) a
local notation "price" => (2*(Polynomial.X+1)^2 : Polynomial ℕ)
local notation "factor" i:arg => (2*(width (FreeSet.index i):ℝ))

def Private (Z : Tags) := ∀ (P : Polynomial ℕ) (F : ∀ i, Table i → ProbComp Bool),
  (∀ i, Mixture (signals i) (F i) (P.eval i)) →
    negligible (fun i ↦ ENNReal.ofReal (dist (χ i) (Z i) (F i)))

def Safe (Z : Tags) := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ Hidden (χ i) (Z i) (P.eval i) (δ i)

def Subsets (Z : Tags) := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧
      ∀ x : K i, NativeMeasure.Active x → ∀ F : Table i → ProbComp Bool,
        Mixture (signals i) F (P.eval i) → atSubset (χ i) (Z i) x F ≤ δ i

theorem constant_le (i : ℕ) : factor i ≤ ((Polynomial.eval i price : ℕ) : ℝ) := by
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_ofNat,Polynomial.eval_one,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (IntervalTriangle.widths i).2.2) (by norm_num)

theorem decay : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^aux i)) := by
  refine negligible_of_eventuallyLE ?_ FreeSet.decay
  filter_upwards [FreeSet.ready] with i hi
  apply ENNReal.ofReal_le_ofReal
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hi.2.1)

theorem simultaneous {Z : Tags} (hp : Private Z) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i, 0 ≤ ε i ∧ Near (χ i) (Z i) (fee i (P.eval i)) (ε i) := by
  choose F hf hm using fun i ↦ maximum (χ i) (Z i) ((FirstMask.budget P).eval i)
  exact ⟨_,hp _ F hf,fun i ↦ ⟨abs_nonneg _,near_le _ _ (FirstMask.bound i P) (hm i)⟩⟩

theorem subsets {Z : Tags} (hp : Private Z) : Subsets Z := by
  intro P
  obtain ⟨ε,he,hn⟩ := simultaneous hp P
  refine ⟨_,scaled price he,Eventually.of_forall fun i ↦ ?_⟩
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (hn i).1,fun x hx F hf ↦ ?_⟩
  exact (at_subset _ _ (hn i).2 x hx F hf).trans
    (mul_le_mul_of_nonneg_right (constant_le i) (hn i).1)

theorem safe {Z : Tags} (hp : Private Z) : Safe Z := by
  intro P
  obtain ⟨ε,he,hn⟩ := simultaneous hp P
  refine ⟨_,negligible_ofReal_add (scaled price he) decay,Eventually.of_forall fun i ↦ ?_⟩
  refine ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hn i).1) (by positivity),fun D hd ↦ ?_⟩
  exact (to_parity _ _ (hn i).1 (hn i).2 D hd).trans
    (add_le_add (mul_le_mul_of_nonneg_right (constant_le i) (hn i).1) le_rfl)

theorem private_iff (Z : Tags) : Private Z ↔ Safe Z := by
  refine ⟨safe,?_⟩
  intro hs P F hf
  obtain ⟨ε,he,ht⟩ := hs (FirstMask.budget P)
  refine negligible_of_eventuallyLE ?_ (scaled price he)
  filter_upwards [ht] with i hi
  apply ENNReal.ofReal_le_ofReal
  exact (to_table _ _ (hidden_le _ _ (FirstMask.bound i P) hi.2) _ (hf i)).trans
    (mul_le_mul_of_nonneg_right (constant_le i) hi.1)

theorem triangle : IntervalTriangle.Private ↔ FirstParity.All :=
  private_iff IntervalOrdinary.correction

theorem ordinary (hl : regular) : Private 0 := IntervalOrdinary.secure hl

theorem ordinary_safe (hl : regular) : Safe 0 := safe (ordinary hl)

theorem ordinary_subsets (hl : regular) : Subsets 0 := subsets (ordinary hl)

end

end FormalProof4FHE.LWE.GSWOneCircular.TableParity
