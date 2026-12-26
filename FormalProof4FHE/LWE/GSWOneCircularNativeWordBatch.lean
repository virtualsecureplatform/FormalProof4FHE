import FormalProof4FHE.LWE.GSWOneCircularNativeWordColumn
import FormalProof4FHE.LWE.GSWOneCircularNativeDoubleParity

/-! # Selecting enough mask words and translating the entire batch -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeWord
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
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

/-! ## Combining the column bounds on a uniform secret -/

section

variable {n m u q r b k w : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Fee" => (1/2:ℝ)^k
local notation "RoomFor" => NativeCube.Room u (r+1) w b k
open NativeCube (Dual Room Representative Tree tree_dual)
open NativeBias (correlated independentMean)
open NativePublic (run bump front)
open NativeParity (Slice accept offset sum_body shift_diff offset_run)
open NativeHalf (after)

variable [NeZero q] (R t : ℕ) {B : ℕ}
local notation "µ" => UniformInterval.sample q R t
local notation "cost" => Reduction.loss m R t B
local notation "bill" => (m:ℝ) * (2 * (cost + Fee))

theorem batch_of_accurate {δ : ℝ} (hd : 0 ≤ δ) (hb : 2^(r+1) ≤ B)
    (s : K) (Z : Raw) (F : Test)
    (hf : ∀ j, offset s Z j ≠ 0 → ∃ e : Fin u ↪ Fin n,
      (∀ i, s (e i) = true) ∧ Accurate µ r δ s j e F) :
    |run µ s Z F - run µ s 0 F| ≤ (m:ℝ) * (2 * (cost + δ)) := by
  rw [abs_sub_comm,offset_run µ s Z,sum_body]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  suffices hh : ∀ j : Pos, |run µ s (front j.val (offset s Z)) F -
      run µ s (front (j.val+1) (offset s Z)) F| ≤ 2*(cost+δ) by
    refine (Finset.sum_le_sum fun j _ ↦ hh j).trans ?_
    simp
  intro j
  rw [shift_diff]
  by_cases hj : offset s Z j = 0
  · have ha : after (NativePublic.shift (front j.val (offset s Z)) F) j (0:Q) =
        NativePublic.shift (front j.val (offset s Z)) F := by
      have hh : (bump j (0:Q) : Raw) = 0 := by simp [bump]
      funext X
      simp [after,hh]
    rw [hj,ha,sub_self,abs_zero]
    unfold Reduction.loss
    positivity
  obtain ⟨e,hs,hf⟩ := hf j hj
  exact one R t hb s j e hs _ (hf.shift _) _

theorem batch (hq : q = 2^w) (h : RoomFor) (hb : 2^(r+1) ≤ B)
    (s : K) (Z : Raw) (F : Test)
    (hf : ∀ j, offset s Z j ≠ 0 → ∃ e : Fin u ↪ Fin n,
      (∀ i, s (e i) = true) ∧ Local r b j e F) :
    |run µ s Z F - run µ s 0 F| ≤ bill := by
  refine batch_of_accurate (u := u) R t (by positivity : 0 ≤ Fee) hb s Z F ?_
  intro j hj
  obtain ⟨e,he,hl⟩ := hf j hj
  exact ⟨e,he,hl.accurate hq h µ s⟩

open NativeParity (selectRow penalty penalty_nonneg penalty_ready mean_penalty run_range)

theorem averaged {l : ℕ} (hq : q = 2^w) (h : RoomFor) (hb : 2^(r+1) ≤ B)
    (P : Pos → Fin u × Fin l ↪ Fin n) (Z : K → Raw) (F : K → Test)
    (hf : ∀ s j, offset s (Z s) j ≠ 0 → ∀ a, Local r b j (selectRow (P j) a) (F s)) :
    (𝔼 s, |run µ s (Z s) (F s) - run µ s 0 (F s)|) ≤ bill + (m:ℝ)*(u*(1/2:ℝ)^l) := by
  have he (s : K) : |run µ s (Z s) (F s) - run µ s 0 (F s)| ≤ bill + penalty P s := by
    by_cases hp : penalty P s < 1
    · refine le_add_of_le_of_nonneg ?_ (penalty_nonneg P s)
      apply batch R t hq h hb
      intro j hj
      obtain ⟨a,ha⟩ := penalty_ready P s hp j
      exact ⟨_,ha,hf s j hj a⟩
    have hh := run_range µ s (Z s) (F s)
    have hg := run_range µ s 0 (F s)
    have ht : 0 ≤ bill := by unfold Reduction.loss; positivity
    exact abs_sub_le_iff.mpr ⟨by linarith [hh.2,hg.1],by linarith [hg.2,hh.1]⟩
  refine (Finset.expect_le_expect fun s _ ↦ he s).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,mean_penalty]

end

/-! ## Selecting a positive fraction of all mask words -/

section

variable {n m u q r b k w : ℕ}
local notation "K" => Bits n
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Fee" => (1/2:ℝ)^k
local notation "RoomFor" => NativeCube.Room u (r+1) w b k
open NativeCube (Dual Room Representative Tree tree_dual)
open NativeBias (correlated independentMean)
open NativePublic (run bump front)
open NativeParity (Slice accept offset sum_body shift_diff offset_run)
open NativeHalf (after)

def ones (s : K) := Finset.univ.filter fun i ↦ s i = true

theorem select (s : K) (hu : u ≤ (ones s).card) :
    ∃ e : Fin u ↪ Fin n, ∀ i, s (e i) = true := by
  let a := (ones s).equivFinOfCardEq rfl
  refine ⟨((Fin.castLEEmb hu).trans a.symm.toEmbedding).trans
    (Function.Embedding.subtype _),fun i ↦ ?_⟩
  exact (Finset.mem_filter.mp (a.symm (Fin.castLEEmb hu i)).property).2

noncomputable def penalty (u : ℕ) (s : K) := (2:ℝ)^u * (1/2:ℝ)^(ones s).card

theorem penalty_large (s : K) (hu : (ones s).card ≤ u) : 1 ≤ penalty u s := by
  rw [penalty,div_pow,one_pow,← div_eq_mul_one_div,le_div_iff₀ (by positivity),one_mul]
  exact pow_le_pow_right₀ (by norm_num) hu

theorem penalty_le (hu : 3*(u+k) ≤ n) : (𝔼 s : K, penalty u s) ≤ Fee := by
  let f := fun (_ : Fin n) (b : Bool) ↦ if b then (1/2:ℝ) else 1
  have he (s : K) : (1/2:ℝ)^(ones s).card = ∏ i, f i (s i) := by
    simp only [f,← Finset.prod_filter,Finset.prod_const,ones]
  have hi (i : Fin n) : (𝔼 a, f i a) = (3/4:ℝ) := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
    norm_num [f]
  simp only [penalty,he,← Finset.mul_expect,NativeDouble.prod_mean f,
    hi,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hy : (3/4:ℝ)^n ≤ (1/2:ℝ)^(u+k) := by
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hu).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine (mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ) ≤ 2^u)).trans_eq ?_
  rw [pow_add,← mul_assoc,← mul_pow]
  norm_num

open NativeParity (run_range)
variable [NeZero q] (R t : ℕ) {B : ℕ}
local notation "µ" => UniformInterval.sample q R t
local notation "cost" => Reduction.loss m R t B
local notation "bill" => (m:ℝ) * (2 * (cost + Fee))

theorem many_of_accurate {δ : ℝ} (hd : 0 ≤ δ) (hb : 2^(r+1) ≤ B)
    (hu : 3*(u+k) ≤ n) (Z : K → Raw) (F : K → Test)
    (hf : ∀ s, u ≤ (ones s).card → ∀ j, offset s (Z s) j ≠ 0 →
      ∃ e : Fin u ↪ Fin n, (∀ i, s (e i) = true) ∧ Accurate µ r δ s j e (F s)) :
    (𝔼 s, |run µ s (Z s) (F s) - run µ s 0 (F s)|) ≤ (m:ℝ) * (2 * (cost + δ)) + Fee := by
  have he (s : K) : |run µ s (Z s) (F s) - run µ s 0 (F s)| ≤
      (m:ℝ) * (2 * (cost + δ)) + penalty u s := by
    by_cases hp : u ≤ (ones s).card
    · refine le_add_of_le_of_nonneg (batch_of_accurate R t hd hb _ _ _ (hf s hp)) ?_
      unfold penalty
      positivity
    have hh := run_range µ s (Z s) (F s)
    have hg := run_range µ s 0 (F s)
    have ht : 0 ≤ (m:ℝ) * (2 * (cost + δ)) := by unfold Reduction.loss; positivity
    have hr := penalty_large s (le_of_not_ge hp)
    exact abs_sub_le_iff.mpr ⟨by linarith [hh.2,hg.1],by linarith [hg.2,hh.1]⟩
  refine (Finset.expect_le_expect fun s _ ↦ he s).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (penalty_le hu)

theorem many (hq : q = 2^w) (h : RoomFor) (hb : 2^(r+1) ≤ B)
    (hu : 3*(u+k) ≤ n) (Z : K → Raw) (F : K → Test)
    (hf : ∀ s, u ≤ (ones s).card → ∀ j, offset s (Z s) j ≠ 0 →
      ∃ e : Fin u ↪ Fin n, (∀ i, s (e i) = true) ∧ Local r b j e (F s)) :
    (𝔼 s, |run µ s (Z s) (F s) - run µ s 0 (F s)|) ≤ bill + Fee := by
  refine many_of_accurate R t (by positivity : 0 ≤ Fee) hb hu Z F ?_
  intro s hs j hj
  obtain ⟨e,he,hl⟩ := hf s hs j hj
  exact ⟨e,he,hl.accurate hq h µ s⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeWord
