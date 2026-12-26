import FormalProof4FHE.LWE.GSWOneCircularNativeDoubleParity

/-! # Adding one independent bit per selected position -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeUnit
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open NativePad (base length Test Fits)
open NativeHints (reserve)

/-! ## A one-bit perturbation of each selected linear hint -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "U" => Finset (Fin (dimension k))
local notation "Half" => (1/2:ℝ)^k

open NativeHints (Label record restore outside labels_fit)
open NativeDouble (prod_mean response response_bound)
open LeftoverHash (binarySubsetSum)

def active (A : U) (w : Ks) := A.filter fun i ↦ w i = true

def extra (A : U) (w : Ks) : V := fun i ↦ if i ∈ A then binaryEmbed w i else 0

def noisy (A : (Cmat) → U) (F : Test k) : Test k := fun p ↦ do
  let w ← $ᵗ Ks
  F (p.1,p.2.1,p.2.2 + extra k (A p.2.1) w)

theorem noisy_fits (A : (Cmat) → U) (F : Test k) {r : ℕ} (hf : Fits k F r) :
    Fits k (noisy k A F) r := by
  intro C h
  exact IntervalCover.Circuit.Gates.Decode.random ($ᵗ Ks)
    (fun w ↦ NativePad.slice k F C (h + extra k (A C) w)) (fun _ ↦ hf C _)

def switch (s w : Ks) : Ks := fun i ↦ (s i) ^^ (w i)

theorem involutive (s : Ks) : Function.Involutive (switch k s) := by
  intro w
  funext i
  unfold switch
  cases s i <;> cases w i <;> rfl

def joint (A : U) (w s : Ks) : V :=
  binaryEmbed s + extra k A (switch k s w)

/-- Where the two summands disagree, the sum is one independently
of the original bit. Elsewhere the record includes the bit. -/
theorem joint_record (A : U) (w s : Ks) :
    joint k A w (restore k (active k A w) (record k (active k A w) s)) = joint k A w s := by
  funext i
  by_cases hi : i ∈ active k A w
  · obtain ⟨ha,hw⟩ := Finset.mem_filter.mp hi
    simp only [joint,Pi.add_apply,extra,ite_eq_left ha,binaryEmbed,switch,hw]
    cases (restore k (active k A w) (record k (active k A w) s)) i <;>
      cases s i <;> simp
  simp only [joint,Pi.add_apply,extra,binaryEmbed,switch,outside k _ s hi]
  rfl

theorem active_moment (A : U) :
    (𝔼 w : Ks, (1/2:ℝ)^(active k A w).card) = (3/4:ℝ)^A.card := by
  let f := fun i (x : Bool) ↦ if i ∈ A ∧ x then (1/2:ℝ) else 1
  have he (w : Ks) : (1/2:ℝ)^(active k A w).card = ∏ i, f i (w i) := by
    simp only [f,← Finset.prod_filter,Finset.prod_const,active]
    congr 2
    ext i
    simp
  simp_rw [he]
  refine (prod_mean f).trans ?_
  have hh (i) : (𝔼 x, f i x) = if i ∈ A then (3/4:ℝ) else 1 := by
    by_cases hi : i ∈ A
    · rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
      norm_num [f,hi]
    simp [f,hi]
  simp only [hh,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.prod_const]

noncomputable def rare (A : U) (w : Ks) : ℝ :=
  if reserve k ≤ (active k A w).card then 0 else 1

theorem rare_bound (A : U) (ha : 3*(reserve k + k) ≤ A.card) :
    (𝔼 w : Ks, rare k A w) ≤ Half := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (1/2)^(reserve k))
  rw [Finset.expect_mul]
  have hh (w : Ks) : rare k A w * (1/2:ℝ)^(reserve k) ≤ (1/2:ℝ)^(active k A w).card := by
    unfold rare
    split
    · rw [zero_mul]; positivity
    next h =>
      rw [one_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  refine (Finset.expect_le_expect fun w _ ↦ hh w).trans ?_
  rw [active_moment]
  refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) ha).trans ?_
  rw [pow_mul,mul_comm Half,← pow_add]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end

/-! ## The centered function after a one-bit perturbation -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Kp" => Bits (length k)
local notation "U" => Finset (Fin (dimension k))
local notation "Budget" => NativeHints.budget k
local notation "Half" => (1/2:ℝ)^k
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ

open NativeHints (Label record restore labels_fit)
open NativeDouble (response response_bound marginal marginal_bound centered)
open NativeProtocol (Approx pull_rank)
open LeftoverHash (binarySubsetSum)

theorem average_rank {J : Type} [Fintype J] [Nonempty J] (T : J → U) (B : J → Scores)
    (hb : ∀ j X s, |B j X s| ≤ 1)
    (hr : ∀ j X s, B j X (restore k (T j) (record k (T j) s)) = B j X s)
    {η : ℝ} (he : (𝔼 j, if reserve k ≤ (T j).card then (0:ℝ) else 1) ≤ η) :
    Approx (fun X s ↦ 𝔼 j, B j X s) Budget η := by
  let K := fun j ↦ if reserve k ≤ (T j).card then B j else (0 : Scores)
  let p := fun _ : J ↦ 1 / (Fintype.card J : ℝ)
  refine ⟨J,inferInstance,p,K,fun _ ↦ by unfold p; positivity,?_,?_,?_,?_⟩
  · simp only [p,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one_div]
    exact div_self (by positivity)
  · intro j
    unfold K
    split
    next hj =>
      let D := fun X (l : Label k (T j)) ↦ B j X (restore k (T j) l)
      have hs : B j = fun X s ↦ D (id X) (record k (T j) s) :=
        funext fun X ↦ funext fun s ↦ (hr j X s).symm
      rw [hs]
      refine (pull_rank D id (record k (T j))).trans ((Matrix.rank_le_card_width _).trans ?_)
      have hh := labels_fit k (T j) hj
      omega
    exact NativeDouble.zero_rank _
  · intro j X s
    unfold K
    split
    · exact hb j X s
    simp
  intro X s
  have ht : (∑ j, p j * K j X s) = 𝔼 j, K j X s := by
    rw [Fintype.expect_eq_sum_div_card]
    unfold p
    rw [← Finset.mul_sum,one_div,div_eq_inv_mul]
  rw [ht,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ((Finset.expect_le_expect fun j _ ↦ ?_).trans he)
  unfold K
  split
  · simp
  simpa only [Pi.zero_apply,sub_zero] using hb j X s

local notation "Selector" => (Cmat) → U
local notation "Coins" => Kp × ((Cmat) × Ks)

noncomputable def tableAt (A : Selector) (F : Test k) (p : Coins) : Scores :=
  fun X s ↦ response k F X p.1 p.2.1
    (binarySubsetSum p.2.1 p.1 + joint k (A p.2.1) p.2.2 s) - marginal k (noisy k A F) X

theorem table_bound (A : Selector) (F : Test k) (p : Coins) (X : Obs) (s : Ks) :
    |tableAt k A F p X s| ≤ 1 := by
  have hp : 0 ≤ marginal k (noisy k A F) X :=
    Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
      Finset.expect_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  unfold tableAt
  refine abs_sub_le_iff.mpr ⟨(sub_le_self _ hp).trans (abs_le.mp
    (response_bound k _ _ _ _ _)).2,?_⟩
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans (abs_le.mp (marginal_bound k _ _)).2

theorem table_mean (A : Selector) (F : Test k) (X : Obs) (s : Ks) :
    centered k (noisy k A F) X s = 𝔼 p, tableAt k A F p X s := by
  rw [NativePad.avg_prod (X := Kp) (Y := ((Cmat) × Ks))]
  simp_rw [NativePad.avg_prod (X := (Cmat)) (Y := Ks)]
  simp only [tableAt,centered,NativeDouble.table,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty]
  apply congrArg (fun x ↦ x - marginal k (noisy k A F) X)
  refine Finset.expect_congr rfl fun t _ ↦ Finset.expect_congr rfl fun C _ ↦ ?_
  simp only [response,NativePad.offset,noisy,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  symm
  refine Fintype.expect_equiv (Equiv.ofBijective (switch k s) (involutive k s).bijective)
    _ _ fun w ↦ ?_
  simp only [NativePad.hint,joint,Equiv.ofBijective_apply,add_assoc]

theorem approximate (A : Selector) (F : Test k) (ha : ∀ C, 3*(reserve k+k) ≤ (A C).card) :
    Approx (centered k (noisy k A F)) Budget Half := by
  rw [show centered k (noisy k A F) = (fun X s ↦ 𝔼 p, tableAt k A F p X s) from
    funext fun X ↦ funext fun s ↦ table_mean k A F X s]
  refine average_rank k (fun p ↦ active k (A p.2.1) p.2.2) (tableAt k A F)
    (table_bound k A F) ?_ ?_
  · intro p X s
    simp only [tableAt,joint_record]
  rw [NativePad.avg_prod (X := Kp) (Y := ((Cmat) × Ks))]
  simp_rw [NativePad.avg_prod (X := (Cmat)) (Y := Ks)]
  exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦ Finset.expect_le
    Finset.univ_nonempty fun C _ ↦ rare_bound k (A C) (ha C)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeUnit
