import FormalProof4FHE.LWE.GSWOneCircularDigitOwnerEnergy

/-! # An information-theoretic bound for the complete stored key -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitOwner
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open GSWQuadraticPreimageGSW
open NativeParity (offset offset_run)
open IntervalBits (frame mass out)
open NativeDiagonal (energy energy_mean)
open NativeFixedBody (patch relocate)
open DigitSlice (maskAt addAt draw slice weight avg layer layer_half
  coefficient half_energy shifted Flat line column unit room bill residual)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)

/-! ## An active control determines a row for the response change of variables -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "Col" => Fin (count k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "Level" => Fin Wg
local notation "Fun" => HelperEntropy.Observation k → ℝ

local notation "Card" => (Fintype.card (Bits (dimension k)) : ℝ)

local notation "inc" s:arg => offset s (mark s)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (product factor gadgetBlock
  signal_product at_public at_level)
open IntervalDepth (law observe)

theorem active (s : Ks) (i : Pos) (u : Fin (N+1)) (d : Level) :
    (inc s) (levelRow k (i,u) d) = 0 ∨
      s i = true ∧ ∃ a : R, (inc s) (levelRow k (i,u) d) = 2^d.val * a := by
  rw [NativePatch.stamp_offset,← signal_product,at_level]
  cases hi : s i
  · left
    simp [product,StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.factor,hi]
  right
  refine ⟨rfl,?_⟩
  split
  · exact ⟨_,rfl⟩
  · exact ⟨-product k s (i,u),by rw [neg_mul,mul_neg]⟩

def Via (F : Fun) (i : Pos) (c : Col) (j : ℕ) (L : ℝ) :=
  Flat k F c j L ∨ AtRow k F i c j L

def Fits (F : Fun) (b : ℕ) :=
  ∀ (i : Pos) (u : Fin (N+1)) (d : Level), ∀ j : ℕ, d.val ≤ j → j < W →
    Via k F i (levelRow k (i,u) d) j ((2:ℝ)^b)

def Pay (F : Fun) (c : Col) (δ : ℝ) :=
  ∃ a : (Ks) → ℝ, (𝔼 s, a s) ≤ δ ∧ ∀ s v,
    |mass k F s (v + Pi.single c ((inc s) c)) - mass k F s v| ≤ a s

/-- The allowance for a digit can depend on the secret. Only the mean of
the allowances is charged to the comparison. -/
def Allow (F : Fun) (i : Pos) (c : Col) (j : ℕ) (ε : ℝ) :=
  ∃ a : (Ks) → ℝ, (𝔼 s, a s) ≤ ε ∧ ∀ s, 0 ≤ a s ∧
    (s i = true → ∀ z, |coefficient k F s c j z| ≤ a s)

theorem cover_of_allow (F : Fun) (c : Col) (i : Pos) (d : Level) {ε : ℝ}
    (h : ∀ j : ℕ, d.val ≤ j → j < W → Allow k F i c j ε) (he : 0 ≤ ε)
    (ha : ∀ s : Ks, (inc s) c = 0 ∨ s i = true ∧ ∃ a : R, (inc s) c = 2^d.val * a) :
    Pay k F c (2 * ((W:ℝ)*ε)) := by
  have each (j : ℕ) : ∃ a : (Ks) → ℝ, (𝔼 s, a s) ≤ ε ∧ ∀ s, 0 ≤ a s ∧
      (j ∈ Finset.Ico d.val W → s i = true → ∀ z, |coefficient k F s c j z| ≤ a s) := by
    by_cases hj : j ∈ Finset.Ico d.val W
    · obtain ⟨hd,hw⟩ := Finset.mem_Ico.mp hj
      obtain ⟨a,hu,ht⟩ := h j hd hw
      exact ⟨a,hu,fun s ↦ ⟨(ht s).1,fun _ ↦ (ht s).2⟩⟩
    exact ⟨fun _ ↦ 0,by simpa using he,fun _ ↦ ⟨le_rfl,fun ht ↦ (hj ht).elim⟩⟩
  choose b hb ht using each
  refine ⟨fun s ↦ 2 * ∑ j ∈ Finset.range W, b j s,?_,?_⟩
  · rw [← Finset.mul_expect,Finset.expect_sum_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range W) (fun j _ ↦ hb j)
  intro s v
  rcases ha s with h0|⟨hi,a,ha⟩
  · rw [h0,Pi.single_zero,add_zero,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ (ht j s).1)
  rw [ha]
  refine (column k F s v c a (d.isLt.le : d.val ≤ W)
    (fun j ↦ b j s) (fun j hj ↦ (ht j s).2 hj hi)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
    (fun j _ _ ↦ (ht j s).1)

theorem cover (F : Fun) (c : Col) (i : Pos) (d : Level) {L ε : ℝ}
    (h : ∀ j : ℕ, d.val ≤ j → j < W → Via k F i c j L)
    (he : 0 ≤ ε) (hL : L ≤ ε^2 * Card)
    (ha : ∀ s : Ks, (inc s) c = 0 ∨ s i = true ∧ ∃ a : R, (inc s) c = 2^d.val * a) :
    Pay k F c (2 * ((W:ℝ)*ε)) := by
  apply cover_of_allow k F c i d _ he ha
  intro j hd hw
  rcases h j hd hw with h0|h1
  · obtain ⟨a,hu,ht⟩ := DigitSlice.envelope k F c j h0 he hL
    exact ⟨a,hu,fun s ↦ ⟨(abs_nonneg _).trans (ht s 0),fun _ ↦ ht s⟩⟩
  exact envelope k F i c j h1 he hL

end

/-! ## Comparing a complete stored key with a key for zero -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Raw" => HelperEntropy.Observation k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "Fun" => HelperEntropy.Observation k → ℝ

local notation "inc" s:arg => offset s (mark s)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (product factor gadgetBlock
  signal_product at_public at_level)
open IntervalDepth (law observe)

theorem all_columns (F : Fun) {b : ℕ} (hb : b + 2*k ≤ N) (h : Fits k F b) (c : Col) :
    Pay k F c (2 * ((W:ℝ)*((1/2:ℝ)^k))) := by
  apply NativePad.columns k (P := fun a ↦ Pay k F a (2 * ((W:ℝ)*((1/2:ℝ)^k)))) _ _ c
  · intro j
    refine ⟨fun _ ↦ 0,?_,?_⟩
    · rw [Fintype.expect_const]
      positivity
    intro s v
    simp [NativePatch.stamp_col,NativePad.mark,NativePad.field_public]
  intro i u d
  exact cover k F _ i d (h i u d) (by positivity) (room k hb)
    (fun s ↦ active k s i u d)

theorem accumulate (F : Fun) (a : (Col) → (Ks) → ℝ) (s : Ks)
    (ha : ∀ c v, |mass k F s (v + Pi.single c ((inc s) c)) - mass k F s v| ≤ a c s)
    (v : Body) (C : Finset (Col)) :
    |mass k F s (v + ∑ c ∈ C, Pi.single c ((inc s) c)) - mass k F s v| ≤
      ∑ c ∈ C, a c s := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert c C hc ih =>
    rw [Finset.sum_insert hc,Finset.sum_insert hc,add_comm (Pi.single _ _),← add_assoc]
    exact (abs_sub_le _ _ _).trans (add_le_add (ha c _) ih)

theorem batch_of_pay (F : Fun) {δ : ℝ} (h : ∀ c, Pay k F c δ) :
    ∃ a : (Ks) → ℝ, (𝔼 s, a s) ≤ (count k:ℝ) * δ ∧
      ∀ s v, |mass k F s (v + inc s) - mass k F s v| ≤ a s := by
  choose a ha ht using (show ∀ c, ∃ a : (Ks) → ℝ, (𝔼 s, a s) ≤ δ ∧ ∀ s v,
      |mass k F s (v + Pi.single c ((inc s) c)) - mass k F s v| ≤ a s from h)
  refine ⟨fun s ↦ ∑ c, a c s,?_,?_⟩
  · rw [Finset.expect_sum_comm]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun c _ ↦ ha c)
  intro s v
  have he : (∑ c, Pi.single c ((inc s) c)) = inc s := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← he]
  exact accumulate k F a s (fun c ↦ ht c s) v _

theorem batch (F : Fun) {b : ℕ} (hb : b + 2*k ≤ N) (h : Fits k F b) :
    ∃ a : (Ks) → ℝ, (𝔼 s, a s) ≤ residual k ∧
      ∀ s v, |mass k F s (v + inc s) - mass k F s v| ≤ a s :=
  batch_of_pay k F (all_columns k F hb h)

theorem fixed_secret (χ : ProbComp R) (f : ViewObserver k) (s : Ks) {a : ℝ}
    (ha : ∀ v, |mass k (out k f) s (v + inc s) - mass k (out k f) s v| ≤ a) :
    |law k χ mark s f - law k χ 0 s f| ≤ a := by
  have hz : offset s (0 : Raw) = 0 := by simp [NativeParity.offset]
  rw [law,law,offset_run,Pi.zero_apply,offset_run χ s 0,hz]
  change |observe k χ f s (inc s) - observe k χ f s 0| ≤ _
  rw [IntervalDepth.response_eq,IntervalDepth.response_eq]
  apply DigitSlice.expect_bound
  intro e
  simp only [add_zero,add_assoc,add_comm (inc s) e]
  exact ha e

theorem bound_of_pay (χ : ProbComp R) (f : ViewObserver k)
    {δ : ℝ} (h : ∀ c, Pay k (out k f) c δ) :
    advantage g N pub χ f ≤ (count k:ℝ) * δ := by
  obtain ⟨a,ha,ht⟩ := batch_of_pay k _ h
  change |score (GSWOneCircular.real g N pub χ) f - score (GSWOneCircular.zero g N pub χ) f| ≤ _
  rw [IntervalDepth.real_law,IntervalDepth.zero_law,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_ ha)
  exact Finset.expect_le_expect fun s _ ↦ fixed_secret k χ f s (ht s)

theorem bound (χ : ProbComp R) (f : ViewObserver k)
    {b : ℕ} (hb : b + 2*k ≤ N) (h : Fits k (out k f) b) :
    advantage g N pub χ f ≤ residual k :=
  bound_of_pay k χ f (all_columns k _ hb h)

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitOwner
