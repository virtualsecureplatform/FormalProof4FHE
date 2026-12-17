import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSecurity

/-! # Adaptive disclosure of masks with independent translations at each leaf -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)

abbrev Table (j : ℕ) := Matrix (Fin (dimension j)) (Fin (count j)) (ZMod (modulus j))

variable (k : ℕ) {T : Type} (read : Batch k → T) (s : Secret k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)

/-- On this leaf, each body translation can be absorbed in the masks.
The leaf may depend on all bodies and on earlier mask observations. -/
def free (t : T) : Prop :=
  ∀ b : Body k, ∃ Z : Table k, binaryEmbed s ᵥ* Z = b ∧
    ∀ A y, read (A + Z,y) = t ↔ read (A,y) = t

noncomputable def flat (D : Batch k → ℝ) :=
  expectation ($ᵗ Table k) fun A ↦ expectation ($ᵗ Body k) fun b ↦ D (A,b)

theorem leaf (t : T) (h : free k read s t) (a : Body k) :
    expectation ($ᵗ Table k) (fun A ↦
      if read (A,binaryEmbed s ᵥ* A + a) = t then (1:ℝ) else 0) =
    flat k (fun X ↦ if read X = t then 1 else 0) := by
  let D := fun (A : Table k) (b : Body k) ↦
    if read (A,binaryEmbed s ᵥ* A + a + b) = t then (1:ℝ) else 0
  have he (b : Body k) : expectation ($ᵗ Table k) (fun A ↦ D A 0) =
      expectation ($ᵗ Table k) (fun A ↦ D A b) := by
    obtain ⟨Z,hz,hi⟩ := h b
    rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
    refine congrArg (fun x : ℝ ↦ x / _) ?_
    symm
    refine Fintype.sum_equiv (Equiv.addRight Z) _ _ fun A ↦ ?_
    simp only [D,Equiv.coe_addRight,vecMul_add,hz,add_zero,add_right_comm _ b a,hi]
  have hh := expectation_const ($ᵗ Body k) (expectation ($ᵗ Table k) (fun A ↦ D A 0))
  simp only [D,add_zero] at hh
  rw [← hh]
  refine Eq.trans (b := expectation ($ᵗ Body k) (fun b ↦
    expectation ($ᵗ Table k) (fun A ↦ D A b))) ?_ ?_
  · apply congrArg (expectation _)
    funext b
    simpa only [D,add_zero] using he b
  rw [swap,flat]
  apply congrArg (expectation _)
  funext A
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun x : ℝ ↦ x / _) ?_
  exact Fintype.sum_equiv (Equiv.addLeft (binaryEmbed s ᵥ* A + a)) _ _ fun _ ↦ rfl

theorem fresh_leaf (t : T) (h : free k read s t) :
    expectation (fixedKey (fresh k) s) (fun X ↦ if read X = t then (1:ℝ) else 0) =
    flat k (fun X ↦ if read X = t then 1 else 0) := by
  simp only [fixedRealView,GSWBinaryRandomization.realView,Span.bind_E,expectation_pure,add_assoc]
  rw [swap]
  simp_rw [leaf k read s t h,expectation_const]

theorem flat_uniform (D : Batch k → ℝ) :
    flat k D = expectation ($ᵗ Batch k) D := by
  rw [flat,expectation_congr_evalDist
    (FiniteProduct.evalDist_independent_uniform_product (first := Table k) (second := Body k)).symm]
  simp only [Span.bind_E,expectation_pure]

variable [Fintype T]

theorem partition (P : ProbComp (Batch k)) (E : T → Prop) :
    expectation P (fun X ↦ if E (read X) then (1:ℝ) else 0) =
    ∑ t ∈ Finset.univ.filter E, expectation P (fun X ↦ if read X = t then (1:ℝ) else 0) := by
  unfold expectation
  rw [Finset.sum_comm (s := Finset.univ.filter E)]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  simp [Finset.sum_ite_eq]

theorem fresh_event (E : T → Prop) (h : ∀ t, E t → free k read s t) :
    expectation (fixedKey (fresh k) s) (fun X ↦ if E (read X) then (1:ℝ) else 0) =
    expectation ($ᵗ Batch k) (fun X ↦ if E (read X) then (1:ℝ) else 0) := by
  rw [partition k read _ E,partition k read _ E]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [fresh_leaf k read s t (h t (Finset.mem_filter.mp ht).2),flat_uniform]

variable (L : T → Finset (Secret k))

def exposed (t : T) : Prop := ¬ free k read s t ∨ s ∈ L t

def excluded (t : T) : Prop := ¬exposed k read s L t

theorem law_list_at (K : Secret k → ProbComp (Batch k))
    (hk : ∀ u t, free k read u t →
      expectation (K u) (fun X ↦ if read X = t then (1:ℝ) else 0) =
      expectation ($ᵗ Batch k) (fun X ↦ if read X = t then 1 else 0)) :
    expectation (K s) (fun X ↦ if s ∈ L (read X) then (1:ℝ) else 0) ≤
    expectation ($ᵗ Batch k) (fun X ↦ if exposed k read s L (read X) then (1:ℝ) else 0) := by
  let E := excluded k read s L
  have he : expectation (K s) (fun X ↦ if E (read X) then (1:ℝ) else 0) =
      expectation ($ᵗ Batch k) (fun X ↦ if E (read X) then 1 else 0) := by
    rw [partition k read _ E,partition k read _ E]
    refine Finset.sum_congr rfl fun t ht ↦ hk s t ?_
    have h := (Finset.mem_filter.mp ht).2
    unfold E excluded exposed at h
    tauto
  have ht (P : ProbComp (Batch k)) :
      expectation P (fun X ↦ if exposed k read s L (read X) then (1:ℝ) else 0) +
      expectation P (fun X ↦ if E (read X) then (1:ℝ) else 0) = 1 := by
    rw [← expectation_add]
    conv_rhs => rw [← expectation_const P 1]
    apply congrArg (expectation _)
    funext x
    by_cases h : exposed k read s L (read x) <;> simp [E,excluded,h]
  have hh := ht (K s)
  have ha := (congrArg (fun z : ℝ ↦ expectation (K s)
    (fun X ↦ if exposed k read s L (read X) then (1:ℝ) else 0) + z) he.symm).trans
      (hh.trans (ht ($ᵗ Batch k)).symm)
  rw [← add_right_cancel ha]
  apply Span.mono_E
  intro X
  by_cases h : s ∈ L (read X)
  · simp [exposed,h]
  simp only [ite_eq_right h]
  split <;> norm_num


theorem list_at :
    expectation (fixedKey (fresh k) s) (fun X ↦ if s ∈ L (read X) then (1:ℝ) else 0) ≤
    expectation ($ᵗ Batch k) (fun X ↦ if exposed k read s L (read X) then (1:ℝ) else 0) := by
  exact law_list_at k read s L (fixedKey (fresh k)) fun u t h ↦
    (fresh_leaf k read u t h).trans (flat_uniform k _)

noncomputable def hitRate :=
  expectation ($ᵗ Secret k) fun u ↦ expectation (fixedKey (fresh k) u)
    fun X ↦ if u ∈ L (read X) then (1:ℝ) else 0

noncomputable def exceptions (t : T) :=
  Finset.univ.filter fun u : Secret k ↦ ¬free k read u t

theorem law_hit_bound (K : Secret k → ProbComp (Batch k))
    (hk : ∀ u t, free k read u t →
      expectation (K u) (fun X ↦ if read X = t then (1:ℝ) else 0) =
      expectation ($ᵗ Batch k) (fun X ↦ if read X = t then 1 else 0))
     (a b : ℕ) (ha : ∀ t, (exceptions k read t).card ≤ a)
    (hb : ∀ t, (L t).card ≤ b) :
    (expectation ($ᵗ Secret k) fun u ↦ expectation (K u)
      fun X ↦ if u ∈ L (read X) then (1:ℝ) else 0) ≤ ((a:ℝ) + b) / 2^N := by
  refine (Span.mono_E ($ᵗ Secret k) (fun u ↦ law_list_at k read u L K hk)).trans ?_
  rw [swap]
  conv_rhs => rw [← expectation_const ($ᵗ Batch k) (((a:ℝ)+b)/2^N)]
  apply Span.mono_E
  intro X
  let t := read X
  have hc : (Finset.univ.filter (fun u : Secret k ↦ exposed k read u L t)).card ≤ a+b := by
    refine (Finset.card_le_card (t := exceptions k read t ∪ L t) ?_).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (ha t) (hb t)))
    intro u h
    simpa [exceptions,exposed] using (Finset.mem_filter.mp h).2
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Secret,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem hit_bound (a b : ℕ) (ha : ∀ t, (exceptions k read t).card ≤ a)
    (hb : ∀ t, (L t).card ≤ b) :
    hitRate k read L ≤ ((a:ℝ) + b) / 2^N := by
  exact law_hit_bound k read L (fixedKey (fresh k))
    (fun u t h ↦ (fresh_leaf k read u t h).trans (flat_uniform k _)) a b ha hb

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure
