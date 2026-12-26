import FormalProof4FHE.LWE.GSWOneCircularNativeOffsetSamples

/-! # Counting exceptional directions for a projected response -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLabel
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
open NativeSpan (mass applyRow matrix_kernel)
open NativeMeasure (adjust countAt parity applyBit law)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

variable {q n d r : ℕ} [NeZero q]
local notation "V" => Fin d → ZMod q
local notation "S" => Fin n → ZMod q
local notation "Mask" => Matrix (Fin n) (Fin r) (ZMod q)
local notation "Fn" => Matrix (Fin n) (Fin r) (ZMod q) → (Fin r → ZMod q) → ℝ
local notation "MapZ" => Matrix (Fin n) (Fin r) (ZMod q) → (Fin d → ZMod q) → Fin d → ZMod q
open Triangle.FreeMask.Extract.Row (adjacent)
open NativeOffset (Apart part part_same part_nonneg perturbed independent collect split_independent)
local notation "I" => Fin d

def Thin (i : I) (v : V) := ∀ j, j ≠ i → ¬ IsUnit (v j)

def Unusual (z : V) := z ≠ 0 ∧ ∃ i, Thin i z

theorem thin_card (hq : ∃ j, q = 2^j) (i : I) :
    Fintype.card {x : V // Thin i x} * 2^d ≤ Fintype.card (V) * 2 := by
  let X := {x : V // Thin i x}
  let f : X × Bits d → (V) × Bool := fun p ↦
    ((fun j ↦ if p.2 j then p.1.val j + 1 else p.1.val j),p.2 i)
  have hu (x : X) (j : I) (hj : j ≠ i) : IsUnit (x.val j + 1) :=
    (adjacent _ hq).resolve_left (x.property j hj)
  have hf : Function.Injective f := by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    have he := congrArg Prod.fst h
    have hb : b = c := by
      funext j
      by_cases hj : j = i
      · subst j; exact congrArg Prod.snd h
      have ha := congrFun he j
      cases h₁ : b j <;> cases h₂ : c j <;> simp [f,h₁,h₂] at ha ⊢
      · exact x.property j hj (ha.symm ▸ hu y j hj)
      exact y.property j hj (ha ▸ hu x j hj)
    subst c
    refine Prod.ext (Subtype.ext ?_) rfl
    funext j
    have ha := congrFun he j
    cases hb : b j <;> simpa [f,hb] using ha
  simpa only [X,Bits,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    using Fintype.card_le_of_injective f hf

noncomputable def indicator (p : Prop) : ℝ := if p then 1 else 0

theorem mark_nonneg (p : Prop) : 0 ≤ indicator p := by
  unfold indicator; split <;> norm_num

theorem thin_bound (hq : ∃ j, q = 2^j) (i : I) :
    (𝔼 v : V, indicator (Thin i v)) ≤ 2 * (1/2:ℝ)^d := by
  unfold indicator
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one,← Fintype.card_subtype,div_pow,one_pow,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),mul_comm (2:ℝ) (Fintype.card (V):ℝ)]
  exact_mod_cast thin_card hq i

theorem unusual_bound (hq : ∃ j, q = 2^j) :
    (𝔼 z : V, indicator (Unusual z)) ≤ d * (2 * (1/2:ℝ)^d) := by
  have hh (z : V) : indicator (Unusual z) ≤ ∑ i, indicator (Thin i z) := by
    by_cases h : Unusual z
    · obtain ⟨i,hi⟩ := h.2
      refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ indicator (Thin i z))
        (fun j _ ↦ mark_nonneg _) (Finset.mem_univ i))
      simp [indicator,hi,h]
    rw [indicator,ite_eq_right h]
    exact Finset.sum_nonneg fun i _ ↦ mark_nonneg _
  refine (Finset.expect_le_expect fun z _ ↦ hh z).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ ↦ thin_bound hq i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

def removeAt (i : I) (z : V) : Equiv.Perm (V) where
  toFun x j := if j = i then x j else x j - (z j * (z i)⁻¹) * x i
  invFun x j := if j = i then x j else x j + (z j * (z i)⁻¹) * x i
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

def tangent (i j : I) (z : V) : V :=
  Pi.single j 1 - (z j * (z i)⁻¹) • Pi.single i 1

omit [NeZero q] in
theorem tangent_dot (i j : I) (z v : V) :
    v ⬝ᵥ tangent i j z = v j - (z j * (z i)⁻¹) * v i := by
  simp [tangent,dotProduct_sub,dotProduct_smul,dotProduct_single,mul_comm]

omit [NeZero q] in
theorem tangent_zero (i j : I) (z : V) (hz : z = 0 ∨ IsUnit (z i)) :
    z ⬝ᵥ tangent i j z = 0 := by
  rw [tangent_dot]
  rcases hz with rfl|hi
  · simp
  rw [mul_assoc,ZMod.inv_mul_of_unit _ hi,mul_one,sub_self]

omit [NeZero q] in
theorem apart_of_unit (z v u : V) (hz : z ⬝ᵥ u = 0) (hv : IsUnit (v ⬝ᵥ u)) :
    Apart z v := by
  refine ⟨(v ⬝ᵥ u)⁻¹ • u,?_,?_⟩
  · rw [dotProduct_smul,hz,smul_zero]
  rw [dotProduct_smul,smul_eq_mul,ZMod.inv_mul_of_unit _ hv]

omit [NeZero q] in
theorem usual (z : V) (hz : ¬ Unusual z) (j : I) :
    ∃ i, z = 0 ∨ (i ≠ j ∧ IsUnit (z i)) := by
  by_cases he : z = 0
  · exact ⟨j,Or.inl he⟩
  have h : ¬ Thin j z := fun h ↦ hz ⟨he,j,h⟩
  unfold Thin at h
  push Not at h
  obtain ⟨i,hi,hu⟩ := h
  exact ⟨i,Or.inr ⟨hi,hu⟩⟩

omit [NeZero q] in
theorem outside (i : I) (z v : V) (hz : z = 0 ∨ IsUnit (z i))
    (hv : ¬ Thin i (removeAt i z v)) : Apart z v := by
  unfold Thin at hv
  push Not at hv
  obtain ⟨j,hj,hu⟩ := hv
  apply apart_of_unit _ _ _ (tangent_zero i j z hz)
  rw [tangent_dot]
  simpa only [removeAt,Equiv.coe_fn_mk,ite_eq_right hj] using hu

theorem apart_rate (hq : ∃ j, q = 2^j) (hd : 0 < d) (z : V) (hz : ¬ Unusual z) :
    (𝔼 v : V, indicator (¬ Apart z v)) ≤ 2 * (1/2:ℝ)^d := by
  obtain ⟨i,hi⟩ := usual z hz ⟨0,hd⟩
  have hu : z = 0 ∨ IsUnit (z i) := hi.imp_right (fun h ↦ h.2)
  have he : (𝔼 v, indicator (Thin i (removeAt i z v))) = 𝔼 v, indicator (Thin i v) :=
    Fintype.expect_equiv (removeAt i z) _ _ fun _ ↦ rfl
  refine le_trans ?_ (he.le.trans (thin_bound hq i))
  apply Finset.expect_le_expect
  intro v _
  by_cases ht : Thin i (removeAt i z v)
  · unfold indicator
    rw [ite_eq_left ht]
    split <;> norm_num
  rw [indicator,ite_eq_right (not_not.mpr (outside i z v hu ht))]
  exact mark_nonneg _

/-! ## Equality for offsets with independent directions -/

theorem part_equal (hq : ∃ j, q = 2^j) (s : S) (F : Fn) (X : Mask) (z a b : V)
    (ha : Apart z a) (hb : Apart z b) :
    part s F X z a = part s F X z b := by
  obtain ⟨u,hz,hu⟩ := ha
  obtain ⟨v,hw,hv⟩ := hb
  rcases adjacent (b ⬝ᵥ u) hq with h₁|h₁
  · exact (part_same s F X z a u b hz hu h₁).symm
  rcases adjacent (a ⬝ᵥ v) hq with h₂|h₂
  · exact part_same s F X z b v a hw hv h₂
  have hl : IsUnit ((a+b) ⬝ᵥ u) := by rw [add_dotProduct,hu,add_comm]; exact h₁
  have hr : IsUnit ((a+b) ⬝ᵥ v) := by rw [add_dotProduct,hv]; exact h₂
  exact (part_same s F X z a u _ hz hu hl).symm.trans (part_same s F X z b v _ hw hv hr)

def Good (L : MapZ) := ∀ X z, ¬ Unusual z → Apart z (L X z)

noncomputable def mass (s : S) (X : Mask) (z : V) :=
  part s (fun _ _ ↦ 1) X z 0

theorem mass_nonneg (s : S) (X : Mask) (z : V) : 0 ≤ mass s X z :=
  part_nonneg _ _ (fun _ _ ↦ zero_le_one) _ _ _

theorem part_range (s : S) (F : Fn) (X : Mask) (z a : V)
    (hf : ∀ X y, F X y ∈ Set.Icc (0:ℝ) 1) :
    part s F X z a ∈ Set.Icc (0:ℝ) (mass s X z) := by
  refine ⟨part_nonneg _ _ (fun X y ↦ (hf X y).1) _ _ _,?_⟩
  refine Finset.expect_le_expect fun C _ ↦ Finset.expect_le_expect fun Y _ ↦ ?_
  split
  · exact (hf _ _).2
  exact le_rfl

theorem part_gap (hq : ∃ j, q = 2^j) (hd : 0 < d) (s : S) (F : Fn)
    (hf : ∀ X y, F X y ∈ Set.Icc (0:ℝ) 1) (L : MapZ) (hl : Good L)
    (X : Mask) (z : V) :
    |part s F X z (L X z) - 𝔼 v, part s F X z v| ≤
      mass s X z * (indicator (Unusual z) + 2 * (1/2:ℝ)^d) := by
  rw [← Finset.expect_const (ι := V) Finset.univ_nonempty (part s F X z (L X z)),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  have hh (v : V) :
      |part s F X z (L X z) - part s F X z v| ≤ mass s X z := by
    have h := part_range s F X z (L X z) hf
    have g := part_range s F X z v hf
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ g.1).trans h.2,(sub_le_self _ h.1).trans g.2⟩
  by_cases hz : Unusual z
  · refine (Finset.expect_le Finset.univ_nonempty (fun v _ ↦ hh v)).trans ?_
    rw [indicator,ite_eq_left hz]
    exact le_mul_of_one_le_right (mass_nonneg _ _ _) (le_add_of_nonneg_right (by positivity))
  rw [indicator,ite_eq_right hz,zero_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (apart_rate hq hd z hz) (mass_nonneg s X z))
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun v _ ↦ ?_
  by_cases hv : Apart z v
  · rw [part_equal hq s F X z _ _ (hl X z hz) hv,sub_self,abs_zero]
    exact mul_nonneg (mass_nonneg _ _ _) (mark_nonneg _)
  simpa only [indicator,ite_eq_left hv,mul_one] using hh v

end FormalProof4FHE.LWE.GSWOneCircular.NativeLabel
