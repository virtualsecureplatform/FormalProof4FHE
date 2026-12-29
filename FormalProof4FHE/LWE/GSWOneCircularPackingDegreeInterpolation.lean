import FormalProof4FHE.LWE.GSWOneCircularCliquePackingSecurity

/-! # Interpolation from fixed-size selections of packed blocks -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PackingDegree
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
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size)

open Interaction (Groups mean layer monomialAt coeff)

/-! ## Polynomial means on fixed-size layers of a packing -/

section
open Polynomial
variable {n r : ℕ}
local notation "B" => Groups n
local notation "Fn" => Groups n → ℝ

def Degree (r : ℕ) (F : Fn) :=
  ∃ P : ℝ[X], P.natDegree ≤ r ∧ ∀ j ≤ n, mean F j = P.eval (j:ℝ)

theorem law (F : Fn) (j : ℕ) : mean F j = 𝔼 S ∈ layer n j, F S := by
  rw [Finset.expect_eq_sum_div_card,Interaction.count]
  rfl

theorem zero (F : Fn) : mean F 0 = F ∅ := by
  simp [Interaction.mean,layer]

theorem depends {T : B} (ht : T.card ≤ r)
    (F : Fn) (h : ∀ S, F S = F (S ∩ T)) : Degree r F := by
  let P := ∑ U ∈ T.powerset, C (coeff F U) * Interaction.basis U
  have he (S : B) : F S = ∑ U ∈ T.powerset, coeff F U * monomialAt U S := by
    rw [h S,Interaction.expand F (S ∩ T)]
    have hg : T.powerset = Finset.univ.filter (fun U ↦ U ⊆ T) := by ext; simp
    rw [hg,Finset.sum_filter]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    by_cases hu : U ⊆ T <;> simp [monomialAt,Finset.subset_inter_iff,hu]
  refine ⟨P,natDegree_sum_le_of_forall_le _ _ (fun U hu ↦ ?_),?_⟩
  · exact (natDegree_C_mul_le _ _).trans ((Interaction.degree_basis U).trans
      ((Finset.card_le_card (Finset.mem_powerset.mp hu)).trans ht))
  intro j hj
  simp only [P,eval_finsetSum,eval_C_mul,Interaction.eval_basis _ _ hj]
  unfold Interaction.mean
  simp_rw [he]
  rw [Finset.sum_comm,Finset.sum_div]
  simp only [← Finset.mul_sum,mul_div_assoc]

variable {U : Type} [Fintype U]

theorem sum {F : U → Fn} (h : ∀ i, Degree r (F i)) :
    Degree r (fun S ↦ ∑ i, F i S) := by
  choose P hp he using h
  refine ⟨∑ i, P i,natDegree_sum_le_of_forall_le _ _ (fun i _ ↦ hp i),?_⟩
  intro j hj
  simp only [law,Finset.expect_sum_comm,eval_finsetSum,← he _ j hj]

theorem average {F : U → Fn} (h : ∀ i, Degree r (F i)) :
    Degree r (fun S ↦ 𝔼 i, F i S) := by
  obtain ⟨P,hp,he⟩ := sum h
  refine ⟨P * C (Fintype.card U:ℝ)⁻¹,natDegree_mul_le.trans (by simpa using hp),?_⟩
  intro j hj
  simp only [Fintype.expect_eq_sum_div_card,eval_mul,eval_C,← he j hj,
    Interaction.mean,← Finset.sum_div]
  rw [← div_eq_mul_inv,div_right_comm]

end

/-! ## Isolating the higher interactions on the square nodes -/

section
open Polynomial
variable {n r : ℕ}
local notation "Fn" => Groups n → ℝ

open Extrapolate

noncomputable def residual (r : ℕ) (F : Fn) :=
  |difference 1 (r+1) (mean (Interaction.high (r+1) F))|

theorem centered (F : Fn) (hn : (r+1)^2 ≤ n) {ε : ℝ}
    (hh : ∀ j, 1 ≤ j → j ≤ (r+1)^2 → |mean F j| ≤ ε) :
    |(|F ∅|) - residual r F| ≤ (2*((r+1:ℕ):ℝ)) * ε := by
  let m := r+1
  let S := (Finset.range (2*m+1)).erase m
  let f (i : ℕ) := Extrapolate.weight m i * mean F (node 1 m i)
  let c := (Nat.centralBinom m:ℝ)
  have hc : 0 < c := by unfold c; exact_mod_cast Nat.centralBinom_pos m
  have hm : m ∈ Finset.range (2*m+1) := Finset.mem_range.mpr (by omega)
  have hcard : S.card = 2*m := by simp [S, Finset.card_erase_of_mem hm]
  have ho : |f m| = c * |F ∅| := by
    simp only [f,node_center,zero,abs_mul,weight_abs,c,Nat.centralBinom]
  have ht : (∑ i ∈ Finset.range (2*m+1), f i) - f m = ∑ i ∈ S, f i :=
    sub_eq_iff_eq_add.mpr (Finset.sum_erase_add _ f hm).symm
  rw [residual,← Interaction.cancel F _ 1 (by rw [one_mul]; exact hn),difference,abs_div,
    abs_of_pos hc,abs_sub_comm,← mul_div_cancel_left₀ |F ∅| hc.ne',← ho,← sub_div,abs_div,
    abs_of_pos hc,div_le_iff₀ hc]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [ht]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ S, c * ε := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
      obtain ⟨hl,hu⟩ := node_range (d := 1) (Nat.le_of_lt_succ (Finset.mem_range.mp hmem)) hne
      rw [one_mul] at hu
      unfold f
      rw [abs_mul,weight_abs]
      exact mul_le_mul (by unfold c; exact_mod_cast Nat.choose_le_centralBinom i m)
        (hh _ hl hu) (abs_nonneg _) hc.le
    _ = _ := by rw [Finset.sum_const,hcard,nsmul_eq_mul]; unfold m; push_cast; ring

def Near (r : ℕ) (F : Fn) (δ : ℝ) : Prop :=
  ∃ P : ℝ[X], P.natDegree ≤ r ∧ ∀ j ≤ (r+1)^2, |mean F j - P.eval (j:ℝ)| ≤ δ

theorem recover (F : Fn) {ε δ : ℝ} (hp : Near r F δ)
    (hh : ∀ j, 1 ≤ j → j ≤ (r+1)^2 → |mean F j| ≤ ε) :
    |F ∅| ≤ δ + (2*((r+1:ℕ):ℝ)) * (δ + ε) := by
  obtain ⟨P,hP,he⟩ := hp
  have hz := he 0 (Nat.zero_le _)
  rw [zero,Nat.cast_zero] at hz
  refine (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ (P.eval 0))).trans ?_
  refine add_le_add hz (origin_bound 1 P (Nat.lt_succ_of_le hP) _ ?_)
  intro j hj hh'
  rw [one_mul] at hh'
  refine (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ (mean F j))).trans ?_
  rw [abs_sub_comm]
  exact add_le_add (he _ hh') (hh _ hj hh')

end

end FormalProof4FHE.LWE.GSWOneCircular.PackingDegree
