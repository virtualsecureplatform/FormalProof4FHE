import FormalProof4FHE.LWE.GSWOneCircularNativeRoundingCondition

/-! # Conditioning by the position of the first set bit -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRounding
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open StoredParity.Circuit.Correction (Batch)
open StoredParity.Circuit.Correction.Affine (Secret)
open StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open IntervalCover.Circuit.Gates.Decode (unpack)
open Extrapolate (score)
open Sketch (accept)

/-! ## Focusing a signed difference on one prefix -/

section

variable (k : ℕ)
local notation "Ks" => Secret k
local notation "SmallBatch" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k)
local notation "Fn" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k) → Bool
local notation "pivot" => Fin (dimension k)
local notation "zeroBits" => (fun _ : Fin (dimension k) ↦ false)
local notation "Rate" => ((SmallBatch) → Bool) → (Secret k) → ℝ

def matchOn (t s : Ks) (A : Finset (pivot)) := ∀ i ∈ A, s i = t i

noncomputable def part (L : Rate) (t : Ks) (A : Finset (pivot)) (f : Fn) :=
  𝔼 s, if matchOn k t s A then L f s else 0

theorem focus (L : Rate) (h : Selects k L) (t : Ks) (A : Finset (pivot)) (f : Fn) :
    ∃ z, |part k L t A f| ≤ |𝔼 s, L (add k f z) s| := by
  induction A using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨0, ?_⟩
    have hz : add k f 0 = f := by funext X; simp [add]
    simp [part,matchOn,hz]
  | @insert i A hi ih =>
    obtain ⟨T,hT⟩ := h i (t i)
    have e : part k L t (insert i A) f = 𝔼 y, part k L t A (add k f (T y)) := by
      unfold part
      conv_rhs => rw [Finset.expect_comm]
      apply Finset.expect_congr rfl
      intro s _
      have eq : matchOn k t s (insert i A) ↔ s i = t i ∧ matchOn k t s A := by
        simp [matchOn]
      by_cases he : matchOn k t s A <;> simp [eq,he,hT]
    obtain ⟨y,hy⟩ := NativeRounding.fix (fun y ↦ part k L t A (add k f (T y)))
    obtain ⟨z,hz⟩ := ih (add k f (T y))
    refine ⟨z + T y, ?_⟩
    rw [e]
    have hcomp : add k (add k f (T y)) z = add k f (z + T y) := by
      funext X
      simp [add,add_assoc]
    rw [hcomp] at hz
    exact hy.trans hz

def target (i : pivot) : Ks := fun j ↦ decide (j = i)

def First (i : pivot) (s : Ks) := matchOn k (target k i) s (Finset.Iic i)

theorem hit {i : pivot} {s : Ks} (hi : First k i s) : s i = true := by
  simpa [target] using hi i (Finset.mem_Iic.mpr le_rfl)

theorem unique (s : Ks) (hs : s ≠ zeroBits) : ∃! i, First k i s := by
  let A := Finset.univ.filter (fun i ↦ s i = true)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hs
  have hn : A.Nonempty := ⟨j,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Bool.eq_true_of_not_eq_false hj⟩⟩
  let i := A.min' hn
  have hi : s i = true := (Finset.mem_filter.mp (Finset.min'_mem _ hn)).2
  have le (a : pivot) (ha : s a = true) : i ≤ a :=
    Finset.min'_le A a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
  refine ⟨i,?_,?_⟩
  · intro a ha
    have hl := Finset.mem_Iic.mp ha
    by_cases ht : s a = true
    · rw [ht,target,decide_eq_true (le_antisymm hl (le a ht))]
    have he : a ≠ i := fun h ↦ ht (h.symm ▸ hi)
    simp [target,he,Bool.eq_false_iff.mpr ht]
  intro a ha
  have he := ha i (Finset.mem_Iic.mpr (le a (hit k ha)))
  rw [hi,target] at he
  exact (of_decide_eq_true he.symm).symm

end

/-! ## Splitting the signed mean by the first set bit -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Secret k
local notation "SmallBatch" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k)
local notation "Fn" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k) → Bool
local notation "pivot" => Fin (dimension k)
local notation "zeroBits" => (fun _ : Fin (dimension k) ↦ false)
local notation "Rate" => ((SmallBatch) → Bool) → (Secret k) → ℝ

noncomputable def block (L : Rate) (f : Fn) (i : pivot) :=
  𝔼 s, if First k i s then L f s else 0

theorem first_sum (p : (Ks) → ℝ) (s : Ks) (hs : s ≠ zeroBits) :
    ∑ i, (if First k i s then p s else 0) = p s := by
  obtain ⟨i,hi,hu⟩ := unique k s hs
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact ite_eq_left hi
  exact fun j _ h ↦ ite_eq_right fun hj ↦ h (hu j hj)

theorem breakdown (L : Rate) (f : Fn) (s : Ks) :
    L f s = (if s = zeroBits then L f s else 0) +
      ∑ i, (if First k i s then L f s else 0) := by
  by_cases hs : s = zeroBits
  · have hn (i : pivot) : ¬First k i s := fun hi ↦ by
      have ht := hit k hi
      rw [hs] at ht
      contradiction
    simp [hs,show ∀ i, ¬First k i zeroBits from hs ▸ hn]
  rw [ite_eq_right hs,zero_add,first_sum k _ s hs]

theorem pivot_bound (L : Rate) (f : Fn) (h : |L f zeroBits| ≤ 1) :
    ∃ i, |𝔼 s, L f s| ≤ (1 / 2 : ℝ)^k + (N:ℝ) * |block k L f i| := by
  have hn := dim_large k
  let _ : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  obtain ⟨i,hi⟩ := sum_pick (block k L f)
  rw [Fintype.card_fin] at hi
  have he : (𝔼 s, L f s) =
      (𝔼 s, if s = zeroBits then L f s else 0) + ∑ j, block k L f j := by
    simp only [block,← Finset.expect_sum_comm,← Finset.expect_add_distrib]
    exact Finset.expect_congr rfl fun t _ ↦ breakdown k L f t
  refine ⟨i,?_⟩
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ hi)
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Finset.sum_ite_eq', Finset.mem_univ,ite_true,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,
    abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_div_of_nonneg_right h (by positivity)).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))

theorem within {X : Type} [Fintype X] [Nonempty X] {f : X → ℝ}
    (h : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) : (𝔼 i, f i) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Finset.le_expect Finset.univ_nonempty fun i _ ↦ (h i).1,
    Finset.expect_le Finset.univ_nonempty fun i _ ↦ (h i).2⟩

theorem yes_range (b : Bool) : yes b ∈ Set.Icc (0:ℝ) 1 := by cases b <;> simp [yes]

theorem dist_le {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |x-y| ≤ 1 := by
  rw [Set.mem_Icc] at hx hy
  rw [abs_le]
  constructor <;> linarith

theorem bound_response (f : Fn) (s : Ks) : |response k f s| ≤ 1 :=
  dist_le (within (fun _ ↦ yes_range _))
    (within fun _ ↦ within fun _ ↦ yes_range _)

theorem bound_compact (f : Fn) (s : Ks) : |compact k f s| ≤ 1 := by
  rw [compact_eq]
  exact dist_le (within fun _ ↦ within fun _ ↦ yes_range _)
    (within fun _ ↦ within fun _ ↦ yes_range _)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeRounding
