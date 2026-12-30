import FormalProof4FHE.LWE.GSWOneCircularCoarseRefreshSecurity

/-! # Walsh energy from response patterns on a sample of masks -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WalshSample
open Finset
open Prediction (Bits)
open NativeDiagonal (energy probe signs energy_disclose energy_sub)

/-! ## Sampling input points that detect every large disagreement -/

section
variable {X I Z : Type} [Fintype X] [Nonempty X]
variable (F : I → X → Z)

noncomputable def dist (i j : I) : ℝ := 𝔼 x, if F i x = F j x then 0 else 1

def keeps (A : Finset X) (z : I × I) := ∀ x ∈ A, F z.1 x = F z.2 x

noncomputable def left (A : Finset X) (P : Finset (I × I)) := P.filter (keeps F A)

theorem stay (i j : I) :
    (𝔼 x, if F i x = F j x then (1:ℝ) else 0) = 1 - dist F i j := by
  unfold dist
  conv_rhs => lhs; rw [← expect_const (ι := X) univ_nonempty (1:ℝ)]
  rw [← expect_sub_distrib]
  exact expect_congr rfl fun x _ ↦ by split <;> norm_num

theorem one (P : Finset (I × I)) {ε : ℝ} (h : ∀ z ∈ P, ε ≤ dist F z.1 z.2) :
    ∃ x : X, ((left F {x} P).card:ℝ) ≤ (1-ε) * P.card := by
  obtain ⟨x,_,hx⟩ := exists_min_image univ
    (fun x ↦ ((left F {x} P).card:ℝ)) univ_nonempty
  refine ⟨x,(le_expect univ_nonempty hx).trans ?_⟩
  simp only [left,keeps,mem_singleton,forall_eq,← sum_boole,expect_sum_comm,stay]
  have hh := sum_le_sum (s := P) fun z hz ↦ sub_le_sub_left (h z hz) (1:ℝ)
  simpa only [sum_const,nsmul_eq_mul,mul_comm] using hh

theorem sample (P : Finset (I × I)) {ε : ℝ} (hε : ε ≤ 1)
    (h : ∀ z ∈ P, ε ≤ dist F z.1 z.2) (m : ℕ) :
    ∃ A : Finset X, A.card ≤ m ∧ ((left F A P).card:ℝ) ≤ (1-ε)^m * P.card := by
  induction m with
  | zero => exact ⟨∅,le_rfl,by simp [left,card_filter_le]⟩
  | succ m ih =>
    obtain ⟨A,ha,hb⟩ := ih
    obtain ⟨x,hx⟩ := one F (left F A P) fun z hz ↦ h z (mem_filter.mp hz).1
    refine ⟨insert x A,(card_insert_le x A).trans (Nat.succ_le_succ ha),?_⟩
    have he : left F (insert x A) P = left F {x} (left F A P) := by
      ext z
      simp [left,keeps,and_left_comm,and_comm]
    rw [he,pow_succ',mul_assoc]
    exact hx.trans (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hε))

end

section

def tests (n h : ℕ) := 2^h * (2*n+1)

theorem half (h : ℕ) : (1-(1/2:ℝ)^h)^(2^h:ℕ) ≤ 1/2 := by
  let ε := (1/2:ℝ)^h
  have he : 0 ≤ ε := by unfold ε; positivity
  have hl : ε ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hu : (2:ℝ) ≤ (1+ε)^(2^h:ℕ) := by
    refine le_trans ?_ (one_add_mul_le_pow (show (-2:ℝ) ≤ ε by linarith) (2^h))
    rw [Nat.cast_pow,Nat.cast_ofNat,show (2:ℝ)^h*ε=1 by
      unfold ε; rw [← mul_pow]; norm_num]
    norm_num
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  refine (mul_le_mul_of_nonneg_left hu (pow_nonneg (sub_nonneg.mpr hl) _)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hl) (by positivity))
    (by nlinarith [sq_nonneg ε])

theorem few (n h : ℕ) : (1-(1/2:ℝ)^h)^(tests n h) * (2^n)^2 < 1 := by
  have he : (1/2:ℝ)^h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [tests,pow_mul]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr he) _) (half h) _) (by positivity))
  rw [pow_succ,← pow_mul,mul_comm n,div_pow,one_pow]
  field_simp
  norm_num

variable {X I Z : Type} [Fintype X] [Nonempty X] [Fintype I]

theorem covers (F : I → X → Z) {n : ℕ} (hi : Fintype.card I ≤ 2^n) (h : ℕ) :
    ∃ A : Finset X, A.card ≤ tests n h ∧
      ∀ i j, (∀ x ∈ A, F i x = F j x) → dist F i j ≤ (1/2)^h := by
  let ε := (1/2:ℝ)^h
  let P := (univ : Finset (I × I)).filter fun z ↦ ε ≤ dist F z.1 z.2
  have he : ε ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨A,ha,hh⟩ := sample F P he (fun _ hz ↦ (mem_filter.mp hz).2) (tests n h)
  have hP : P.card ≤ (2^n)^2 := by
    refine (card_filter_le _ _).trans ?_
    rw [card_univ,Fintype.card_prod,sq]
    exact Nat.mul_le_mul hi hi
  have hc : ((left F A P).card:ℝ) < 1 :=
    (hh.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hP : (P.card:ℝ) ≤ ((2:ℝ)^n)^2)
      (pow_nonneg (sub_nonneg.mpr he) _))).trans_lt (few n h)
  refine ⟨A,ha,fun i j hj ↦ le_of_not_gt fun hd ↦ ?_⟩
  have hz : (i,j) ∈ left F A P :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd.le⟩,hj⟩
  have hn := card_pos.mpr (show (left F A P).Nonempty from ⟨_,hz⟩)
  exact (not_lt.mpr (by exact_mod_cast (show 1 ≤ (left F A P).card from hn))) hc

end

/-! ## From sampled patterns to the Walsh coefficients of the chosen rows -/

section
variable {X I Z : Type} [Fintype I]

noncomputable def patterns (F : I → X → Z) (A : Finset X) :=
  univ.image (fun i (x : A) ↦ F i x)

theorem subset {J : Type} [Fintype J] (F : I → X → Z) (g : J → I) (A : Finset X) :
    patterns (F ∘ g) A ⊆ patterns F A := by
  intro f hf
  obtain ⟨j,_,rfl⟩ := mem_image.mp hf
  exact mem_image.mpr ⟨g j,mem_univ _,rfl⟩

end

section
variable {n : ℕ}
local notation "K" => Bits n
local notation "R" => Bits n → Bits n → ℝ
local notation "N" => (Fintype.card (Bits n) : ℝ)

theorem difference (F : R) (hf : ∀ i x, F i x ∈ Set.Icc (0:ℝ) 1) (s i j : K) :
    |probe s (fun x ↦ F i x - F j x)| ≤ dist F i j := by
  refine (abs_expect_le _ _).trans (expect_le_expect fun x _ ↦ ?_)
  rw [abs_mul,signs]
  have hx := hf i x
  have hy := hf j x
  have hu : |F i x - F j x| ≤ 1 := abs_sub_le_iff.mpr
    ⟨by linarith [hx.2,hy.1],by linarith [hy.2,hx.1]⟩
  by_cases h : F i x = F j x
  · simp [h]
  simp only [ite_eq_right h]
  split <;> simpa using hu

theorem compress (F : R) (hf : ∀ i x, F i x ∈ Set.Icc (0:ℝ) 1)
    (A : Finset K) {ε : ℝ} (ha : ∀ i j, (∀ x ∈ A, F i x = F j x) → dist F i j ≤ ε) :
    energy F ≤ 2 * ((patterns F A).card + N*ε^2) := by
  let L := patterns F A
  let c : K → L := fun s ↦ ⟨fun x ↦ F s x,mem_image.mpr ⟨s,mem_univ _,rfl⟩⟩
  have hex (a : L) : ∃ i, (fun x : A ↦ F i x) = a.val := by
    obtain ⟨i,_,hi⟩ := mem_image.mp a.property
    exact ⟨i,hi⟩
  choose r hr using hex
  have hc (s : K) : ∀ x ∈ A, F (r (c s)) x = F s x :=
    fun x hx ↦ congrFun (hr (c s)) ⟨x,hx⟩
  let G := F ∘ r ∘ c
  have hg : energy G ≤ L.card := by
    have ht : ∀ i x, |F (r i) x| ≤ 1 :=
      fun i x ↦ by rw [abs_of_nonneg (hf _ _).1]; exact (hf _ _).2
    exact (energy_disclose (F ∘ r) c ht).trans_eq (by rw [Fintype.card_coe])
  have hd : energy (fun s x ↦ G s x - F s x) ≤ N*ε^2 := by
    suffices energy (fun s x ↦ G s x - F s x) ≤ ∑ _ : K, ε^2 by simpa
    refine sum_le_sum fun s _ ↦ ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((difference F hf s _ _).trans (ha _ _ (hc s))) _
  have hu := energy_sub G (fun s x ↦ G s x - F s x)
  simp only [sub_sub_cancel] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (add_le_add hg hd) (by norm_num))

theorem fit {h b : ℕ} (hb : b+2*(h+1) ≤ n) {a : ℝ} (ha : a ≤ 2^b) :
    2 * (a + N*((1/2:ℝ)^(h+1))^2) ≤ 2^(n-2*h) := by
  have hn : N = 2^n := by simp [Bits]
  have ht : a ≤ (2:ℝ)^(n-2*(h+1)) :=
    ha.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have he : N*((1/2:ℝ)^(h+1))^2 = 2^(n-2*(h+1)) := by
    rw [hn,← pow_mul,mul_comm (h+1),div_pow,one_pow,← div_eq_mul_one_div,
      div_eq_iff (by positivity),← pow_add,Nat.sub_add_cancel (by omega)]
  rw [he,show n-2*h=n-2*(h+1)+2 by omega,pow_add]
  linarith only [ht]

def Few {I Z : Type} [Fintype I] (F : I → K → Z) (h : ℕ) :=
  ∃ b, b+2*(h+1) ≤ n ∧
    ∀ A : Finset K, A.card ≤ tests n (h+1) → (patterns F A).card ≤ 2^b

theorem limit {I : Type} [Fintype I] {F : I → K → ℝ} (hf : ∀ i x, F i x ∈ Set.Icc (0:ℝ) 1)
    {h : ℕ} (hp : Few F h) (g : K → I) : energy (F ∘ g) ≤ (2:ℝ)^(n-2*h) := by
  obtain ⟨b,hb,hc⟩ := hp
  obtain ⟨A,ha,he⟩ := covers (F ∘ g) (show Fintype.card (K) ≤ 2^n by simp [Bits]) (h+1)
  refine (compress (F ∘ g) (fun i ↦ hf (g i)) A he).trans (fit hb ?_)
  exact_mod_cast (card_le_card (subset F g A)).trans (hc A ha)

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshSample
