import FormalProof4FHE.LWE.GSWOneCircularWalkLocalBound

/-! # A signed test for the absence of witnesses in a finite set -/

open Filter
open scoped BigOperators Classical FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.OmittedSites

open WalkLocal (Bounded Restricted)

/-! ## Counting subsets and the probability that they are omitted -/

section

variable {ι : Type}
local notation "Sites" => Finset ι
variable {A : Type}

def short (U : Sites) (m : ℕ) := U.powerset.filter (fun T ↦ T.card ≤ m)

theorem mem {U T : Sites} {m : ℕ} : T ∈ short U m ↔ T ⊆ U ∧ T.card ≤ m := by
  simp [short]

theorem number {U : Sites} {m : ℕ} (hm : m ≤ U.card) :
    (short U m).card ≤ U.card.choose m * 2^m := by
  have hs : short U m ⊆ (U.powersetCard m).biUnion Finset.powerset := by
    intro T hT
    obtain ⟨V,ht,hv,hc⟩ := Finset.exists_subsuperset_card_eq
      (mem.mp hT).1 (mem.mp hT).2 hm
    exact Finset.mem_biUnion.mpr ⟨V,Finset.mem_powersetCard.mpr ⟨hv,hc⟩,
      Finset.mem_powerset.mpr ht⟩
  refine ((Finset.card_le_card hs).trans Finset.card_biUnion_le).trans ?_
  rw [← Finset.card_powersetCard,← smul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun V hV ↦ ?_
  rw [Finset.card_powerset,(Finset.mem_powersetCard.mp hV).2]

theorem binomial {m n b : ℕ} (hm : 0 < m) (hn : 6*n ≤ b*m) :
    n.choose m * 2^m ≤ b^m := by
  have hu : n.choose m*m.factorial ≤ n^m := by
    rw [mul_comm,← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < m^m by positivity)
  calc
    _ ≤ n.choose m * 2^m * (3^m*m.factorial) :=
      Nat.mul_le_mul_left _ (MarkMatching.factorial m)
    _ = n.choose m * m.factorial * (2*3)^m := by rw [mul_pow]; ring
    _ ≤ n^m * (2*3)^m := Nat.mul_le_mul_right _ hu
    _ = (6*n)^m := by rw [← mul_pow,mul_comm]
    _ ≤ (b*m)^m := Nat.pow_le_pow_left hn _
    _ = _ := mul_pow _ _ _

theorem expand {n a d : ℕ} (hd : 0 < d) (h : a*d ≤ n) (m : ℕ) :
    a.choose m * d^m ≤ n.choose m := by
  have ht : a.descFactorial m * d^m ≤ n.descFactorial m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hl : (a-m)*d ≤ n-m := by
        rw [Nat.sub_mul]
        have hh := Nat.le_mul_of_pos_right m hd
        omega
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ']
      exact (show (a-m)*a.descFactorial m*(d*d^m) =
        (a-m)*d*(a.descFactorial m*d^m) by ring).trans_le (Nat.mul_le_mul hl ih)
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc] at ht
  exact Nat.le_of_mul_le_mul_left ht (Nat.factorial_pos _)

variable [DecidableEq ι]

theorem count {U X : Sites} {a : ℕ} (hx : X ⊆ U) :
    ((U.powersetCard a).filter (fun T ↦ X ⊆ T)).card ≤
      (U.card-X.card).choose (a-X.card) := by
  rw [← Finset.card_sdiff_of_subset hx,← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun T ↦ T \ X) ?_ ?_
  · intro T ht
    obtain ⟨hT,hx'⟩ := Finset.mem_filter.mp ht
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hT
    refine Finset.mem_powersetCard.mpr ⟨?_,by rw [Finset.card_sdiff_of_subset hx',hc]⟩
    exact fun i hi ↦ Finset.mem_sdiff.mpr ⟨hs (Finset.mem_sdiff.mp hi).1,
      (Finset.mem_sdiff.mp hi).2⟩
  · intro P hp T ht he
    have hP := (Finset.mem_filter.mp hp).2
    have hT := (Finset.mem_filter.mp ht).2
    exact (Finset.sdiff_union_of_subset hP).symm.trans
      ((congrArg (fun W ↦ W ∪ X) he).trans (Finset.sdiff_union_of_subset hT))

theorem cover {U X : Sites} {a d m : ℕ} (hd : 0 < d)
    (h : a*d ≤ U.card) (hm : m ≤ X.card) :
    ((U.powersetCard a).filter (fun T ↦ X ⊆ T)).card * d^m ≤ (U.powersetCard a).card := by
  by_cases he : ((U.powersetCard a).filter (fun T ↦ X ⊆ T)).Nonempty
  · obtain ⟨T,ht⟩ := he
    obtain ⟨ht,hx⟩ := Finset.mem_filter.mp ht
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp ht
    have ha := (Finset.card_le_card hx).trans_eq hc
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (Finset.card_le_card (hx.trans hs)))
    rw [Finset.card_powersetCard,mul_right_comm]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (count (a := a) (hx.trans hs)))).trans ?_
    rw [mul_comm _ (U.card.choose _),← Nat.choose_mul ha,mul_assoc]
    apply Nat.mul_le_mul_left
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd hm)).trans (expand hd h _)
  rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty,zero_mul]
  exact Nat.zero_le _

theorem probability {U X : Sites} {a d m : ℕ} (hd : 0 < d)
    (h : a*d ≤ U.card) (hm : m ≤ X.card) :
    (𝔼 T ∈ U.powersetCard a, if X ⊆ T then (1:ℝ) else 0) ≤ 1/d^m := by
  have ha := (Nat.le_mul_of_pos_right a hd).trans h
  have hp : 0 < ((U.powersetCard a).card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.powersetCard_nonempty.mpr ha)
  rw [Finset.expect_eq_sum_div_card,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one,div_le_div_iff₀ hp (by positivity),one_mul]
  exact_mod_cast cover hd h hm

end

/-! ## A signed test exact on small sets of witnesses -/

section

variable {ι : Type} [DecidableEq ι]
local notation "Sites" => Finset ι
variable {A : Type}

noncomputable def zero (X : Sites) : ℝ := if X = ∅ then 1 else 0

noncomputable def hit (U X : Sites) : ℝ := if X ⊆ U then 1 else 0

noncomputable def cut (m : ℕ) (U X : Sites) : ℝ :=
  ∑ T ∈ short U m, (-1:ℝ)^T.card * ∑ B ∈ T.powerset, (-1:ℝ)^B.card * hit (U \ B) X

theorem alternating (X : Sites) :
    ∑ B ∈ X.powerset, (-1:ℝ)^B.card = zero X := by
  unfold zero
  exact_mod_cast (Finset.sum_powerset_neg_one_pow_card (x := X))

theorem inside {U X : Sites} (hx : X ⊆ U) (T : Sites) :
    ∑ B ∈ T.powerset, (-1:ℝ)^B.card * hit (U \ B) X =
      if T ⊆ X then 1 else 0 := by
  have hf : T.powerset.filter (fun B ↦ X ⊆ U \ B) = (T \ X).powerset := by
    ext B
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.subset_iff,Finset.mem_sdiff]
    exact ⟨fun ⟨ht,he⟩ i hi ↦ ⟨ht hi,fun hi' ↦ (he hi').2 hi⟩,
      fun hb ↦ ⟨fun _ hi ↦ (hb hi).1,fun _ hi ↦ ⟨hx hi,fun hi' ↦ (hb hi').2 hi⟩⟩⟩
  simp only [hit,mul_ite,mul_one,mul_zero]
  rw [← Finset.sum_filter,hf,alternating,zero]
  simp only [Finset.sdiff_eq_empty_iff_subset]

theorem formula {U X : Sites} (hx : X ⊆ U) (m : ℕ) :
    cut m U X = ∑ T ∈ short X m, (-1:ℝ)^T.card := by
  have he : (short U m).filter (fun T ↦ T ⊆ X) = short X m := by
    ext T
    simp only [Finset.mem_filter,mem]
    exact ⟨fun h ↦ ⟨h.2,h.1.2⟩, fun h ↦ ⟨⟨h.1.trans hx,h.2⟩,h.1⟩⟩
  simp only [cut,inside hx,mul_ite,mul_one,mul_zero]
  rw [← Finset.sum_filter,he]

theorem outside {U X : Sites} (hx : ¬ X ⊆ U) (m : ℕ) :
    cut m U X = 0 ∧ zero X = 0 := by
  have hn (B : Sites) : ¬ X ⊆ U \ B := fun h ↦ hx (h.trans Finset.sdiff_subset)
  have hh : X ≠ ∅ := fun he ↦ hx (he.symm ▸ Finset.empty_subset _)
  simp [cut,hit,hn,zero,hh]

theorem exact_small {X : Sites} {m : ℕ} (hm : X.card ≤ m) (U : Sites) :
    cut m U X = zero X := by
  by_cases h : X ⊆ U
  · have he : short X m = X.powerset := by
      ext T
      rw [mem,Finset.mem_powerset]
      exact ⟨And.left,fun ht ↦ ⟨ht,(Finset.card_le_card ht).trans hm⟩⟩
    rw [formula h,he,alternating]
  rw [(outside h m).1,(outside h m).2]

theorem deviation {X : Sites} {m b : ℕ} (hm : m < X.card) (U : Sites)
    (hb : (short U m).card ≤ b) :
    |cut m U X - zero X| ≤ (if X ⊆ U then (1:ℝ) else 0) * b := by
  split
  next h =>
    have hn : X ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
      (Finset.card_pos.mp (Nat.zero_le m |>.trans_lt hm))
    rw [formula h,zero,ite_eq_right hn,sub_zero,one_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hs : short X m ⊆ short U m :=
      fun _ ht ↦ mem.mpr ⟨(mem.mp ht).1.trans h,(mem.mp ht).2⟩
    simp only [abs_pow,abs_neg,abs_one,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (Finset.card_le_card hs).trans hb
  next h => rw [(outside h m).1,(outside h m).2,sub_zero,abs_zero,zero_mul]

noncomputable def estimate (F : Sites) (a m : ℕ) (X : Sites) : ℝ :=
  𝔼 U ∈ F.powersetCard a, cut m U X

def Size (ι : Type) (a m b : ℕ) :=
  ∀ U : Finset ι, U.card = a → (short U m).card ≤ b

theorem error {F : Sites} {a d m b : ℕ} (hd : 0 < d) (h : a*d ≤ F.card)
    (hb : Size ι a m b) (X : Sites) :
    |estimate F a m X - zero X| ≤ (1/(d:ℝ)^m)*b := by
  have hp : (F.powersetCard a).Nonempty :=
    Finset.powersetCard_nonempty.mpr ((Nat.le_mul_of_pos_right a hd).trans h)
  by_cases hm : X.card ≤ m
  · rw [estimate]
    simp_rw [exact_small hm]
    rw [Finset.expect_const hp,sub_self,abs_zero]
    positivity
  have hm' := Nat.lt_of_not_ge hm
  unfold estimate
  rw [← Finset.expect_const hp (zero X),← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (probability hd h hm'.le) (Nat.cast_nonneg b))
  rw [Finset.expect_mul]
  exact Finset.expect_le_expect fun U hu ↦ deviation hm' U (hb U (Finset.mem_powersetCard.mp hu).2)

end

end FormalProof4FHE.LWE.GSWOneCircular.OmittedSites
