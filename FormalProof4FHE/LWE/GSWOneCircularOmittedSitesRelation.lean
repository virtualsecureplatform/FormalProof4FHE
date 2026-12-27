import FormalProof4FHE.LWE.GSWOneCircularOmittedSitesSubsets

/-! # Testing a relation with a fixed fraction of positions omitted -/

open Filter
open scoped BigOperators Classical FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.OmittedSites

open WalkLocal (Bounded Restricted)

/-! ## Transferring local tests to the absence of witnesses -/

section

variable {ι : Type} [DecidableEq ι]
local notation "Sites" => Finset ι
variable {A : Type}
local notation "Fn" => A → ℝ

variable {L : (A → ℝ) →ₗ[ℝ] ℝ} {X : A → Finset ι} {ε : ℝ}

theorem signed {I : Type} (S : Finset I) (e : I → ℕ) (f : I → Fn)
    (h : ∀ i ∈ S, |L (f i)| ≤ ε) :
    |L (fun x ↦ ∑ i ∈ S, (-1:ℝ)^e i * f i x)| ≤ S.card * ε := by
  have hh : (fun x ↦ ∑ i ∈ S, (-1:ℝ)^e i * f i x) =
      ∑ i ∈ S, fun x ↦ (-1:ℝ)^e i * f i x := by
    funext x
    rw [Finset.sum_apply]
  rw [hh,map_sum,← nsmul_eq_mul,← Finset.sum_const]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [WalkLocal.scalar,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact h i hi

theorem at_set {U : Sites} {m b : ℕ} (he : 0 ≤ ε) (hb : (short U m).card ≤ b)
    (h : ∀ B ∈ short U m, |L (fun x ↦ hit (U \ B) (X x))| ≤ ε) :
    |L (fun x ↦ cut m U (X x))| ≤ b * ((2:ℝ)^m * ε) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hb)
    (show (0:ℝ) ≤ 2^m * ε by positivity))
  refine signed _ Finset.card (fun T x ↦
    ∑ B ∈ T.powerset, (-1:ℝ)^B.card * hit (U \ B) (X x)) fun T ht ↦ ?_
  obtain ⟨hu,hc⟩ := mem.mp ht
  refine le_trans (signed (ε := ε) T.powerset Finset.card (fun B x ↦ hit (U \ B) (X x))
    fun B hB ↦ ?_) ?_
  · have hs := Finset.mem_powerset.mp hB
    exact h B (mem.mpr ⟨hs.trans hu,(Finset.card_le_card hs).trans hc⟩)
  rw [Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hc) he

theorem averaged {F : Sites} {a m b : ℕ} (ha : a ≤ F.card)
    (he : 0 ≤ ε) (hb : Size ι a m b)
    (h : ∀ U ∈ F.powersetCard a, ∀ B ∈ short U m,
      |L (fun x ↦ hit (U \ B) (X x))| ≤ ε) :
    |L (fun x ↦ estimate F a m (X x))| ≤ b * ((2:ℝ)^m * ε) := by
  let g (U : Sites) (x : A) := cut m U (X x)
  have heq : (fun x ↦ estimate F a m (X x)) = 𝔼 U ∈ F.powersetCard a, g U := by
    funext x
    simp only [estimate,g,Finset.expect,Finset.sum_apply,Pi.smul_apply]
  rw [heq,show L (𝔼 U ∈ F.powersetCard a, g U) =
    𝔼 U ∈ F.powersetCard a, L (g U) from map_expect (L.restrictScalars ℚ≥0) g _]
  refine (Finset.abs_expect_le _ _).trans
    (Finset.expect_le (Finset.powersetCard_nonempty.mpr ha) fun U hu ↦ ?_)
  exact at_set he (hb U (Finset.mem_powersetCard.mp hu).2) (h U hu)

noncomputable def cost (d m b : ℕ) (ε : ℝ) :=
  (1/(d:ℝ)^m)*b + b * ((2:ℝ)^m * ε)

theorem test {F : Sites} {a d m b : ℕ} (hl : Bounded L)
    (hd : 0 < d) (hs : a*d ≤ F.card) (he : 0 ≤ ε) (hb : Size ι a m b)
    (h : ∀ U ∈ F.powersetCard a, ∀ B ∈ short U m,
      |L (fun x ↦ hit (U \ B) (X x))| ≤ ε) :
    |L (fun x ↦ zero (X x))| ≤ cost d m b ε := by
  let g (x : A) := estimate F a m (X x)
  let f (x : A) := zero (X x)
  have hh := hl (fun x ↦ g x - f x) _ (by positivity) (fun x ↦ error hd hs hb (X x))
  rw [WalkLocal.subtract,abs_sub_comm] at hh
  have hp := averaged ((Nat.le_mul_of_pos_right a hd).trans hs) he hb h
  change |L f| ≤ _
  rw [← sub_zero (L f)]
  exact (abs_sub_le _ (L g) _).trans (add_le_add hh (by rwa [sub_zero]))

end

/-! ## Applying the test first to rows and then to columns -/

section

variable {r : ℕ} {A : Type}
local notation "Sites" => Finset (Fin r)
local notation "Rel" => Fin r → Fin r → Prop
local notation "Op" => (A → ℝ) →ₗ[ℝ] ℝ
local notation "all" => (Finset.univ : Finset (Fin r))

noncomputable def rows (R : Rel) := Finset.univ.filter fun i ↦ ∃ j, R i j

noncomputable def columns (R : Rel) (S : Sites) := Finset.univ.filter fun j ↦ ∃ i ∉ S, R i j

theorem rows_eq (R : Rel) :
    (if PairWalk.empty R then (1:ℝ) else 0) = zero (rows R) := by
  have he : rows R = ∅ ↔ PairWalk.empty R := by
    simp [rows,PairWalk.empty,Finset.eq_empty_iff_forall_notMem]
  simp only [zero,he]

theorem columns_eq (R : Rel) (S : Sites) :
    hit S (rows R) = zero (columns R S) := by
  have he : rows R ⊆ S ↔ columns R S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    simp only [rows,columns,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro h j ⟨i,hi,hr⟩
      exact hi (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hr⟩))
    intro h i hi
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hi).2
    exact Classical.byContradiction fun hh ↦ h j ⟨i,hh,hj⟩
  by_cases h : columns R S = ∅ <;> simp [hit,zero,he,h]

theorem local_test (R : A → Rel) (S T : Sites) :
    WalkLocal.Local R (S ∩ T)ᶜ (fun x ↦ hit T (columns (R x) S)) := by
  refine ⟨fun x ↦ ?_,?_⟩
  · simp only [hit]
    split <;> norm_num
  intro x y h
  have he : columns (R x) S ⊆ T ↔ columns (R y) S ⊆ T := by
    have hi {i} (h : i ∉ S) : i ∈ (S ∩ T)ᶜ := by simp [h]
    have hj {j} (h : j ∉ T) : j ∈ (S ∩ T)ᶜ := by simp [h]
    constructor
    · intro hx j hy
      obtain ⟨i,ha,hb⟩ := (Finset.mem_filter.mp hy).2
      by_contra hn
      exact hn (hx (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,i,ha,(h _ (hi ha) _ (hj hn)).mpr hb⟩))
    intro hy j hx
    obtain ⟨i,ha,hb⟩ := (Finset.mem_filter.mp hx).2
    by_contra hn
    exact hn (hy (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,i,ha,(h _ (hi ha) _ (hj hn)).mp hb⟩))
  by_cases h : columns (R y) S ⊆ T <;> simp [hit,he,h]

theorem places {U V B C : Sites} (hv : V ⊆ U) :
    (((U \ B) ∩ (V \ C))ᶜ).card + V.card ≤ r + B.card + C.card := by
  have ht : V ⊆ (U \ B) ∩ (V \ C) ∪ B ∪ C := by
    intro i hi
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    by_cases hb : i ∈ B
    · exact Or.inl (Or.inr hb)
    by_cases hc : i ∈ C
    · exact Or.inr hc
    exact Or.inl (Or.inl ⟨⟨hv hi,hb⟩,hi,hc⟩)
  have hh := (Finset.card_le_card ht).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
      (Finset.card_union_le _ _) C.card))
  rw [Finset.card_compl,Fintype.card_fin]
  have hp := Finset.card_le_univ ((U \ B) ∩ (V \ C))
  rw [Fintype.card_fin] at hp
  omega

theorem twice {L : Op} {R : A → Rel} {a₁ a₂ d₁ d₂ b₁ b₂ m₁ m₂ c : ℕ} {ε : ℝ}
    (hl : Bounded L) (he : 0 ≤ ε) (hr : Restricted L R c ε)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (h₁ : a₁*d₁ ≤ r) (h₂ : a₂*d₂ ≤ a₁)
    (hb₁ : Size (Fin r) a₁ m₁ b₁) (hb₂ : Size (Fin r) a₂ m₂ b₂)
    (hc : r + m₁ + m₂ ≤ c + a₂) :
    |L (fun x ↦ if PairWalk.empty (R x) then 1 else 0)| ≤
      cost d₁ m₁ b₁ (cost d₂ m₂ b₂ ε) := by
  simp_rw [rows_eq]
  have hn : 0 ≤ cost d₂ m₂ b₂ ε := by unfold cost; positivity
  refine test (F := all) hl hd₁ (by simpa using h₁) hn hb₁ ?_
  intro U hU B hB
  obtain ⟨_,hu⟩ := Finset.mem_powersetCard.mp hU
  simp_rw [columns_eq]
  refine test (F := U) hl hd₂ (h₂.trans_eq hu.symm) he hb₂ ?_
  intro V hV C hC
  obtain ⟨hv,ht⟩ := Finset.mem_powersetCard.mp hV
  have := places (B := B) (C := C) hv
  have hb := (mem.mp hB).2
  have hg := (mem.mp hC).2
  exact hr ((U \ B) ∩ (V \ C))ᶜ _ (by omega) (local_test R (U \ B) (V \ C))

end

/-! ## An exponential estimate while keeping a linear number of positions hidden -/

section

variable {r : ℕ} {A : Type}
local notation "Rel" => Fin r → Fin r → Prop
local notation "Op" => (A → ℝ) →ₗ[ℝ] ℝ

theorem scaled {a b c : ℕ} (h : a+c ≤ b) :
    (2:ℝ)^a * (1/2:ℝ)^b ≤ (1/2:ℝ)^c := by
  rw [div_pow,div_pow,one_pow,one_pow,← mul_div_assoc,mul_one,div_le_div_iff₀
    (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

theorem cost_two {v m w i j : ℕ} {ε : ℝ} (he : ε ≤ (1/2:ℝ)^i)
    (h₁ : w+(j+1) ≤ v*m) (h₂ : w+m+(j+1) ≤ i) :
    cost (2^v) m (2^w) ε ≤ (1/2:ℝ)^j := by
  simp only [cost,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  have ha := scaled h₁
  rw [div_pow,one_pow,mul_comm ((2:ℝ)^w)] at ha
  have hb := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℝ)^(w+m))).trans (scaled h₂)
  rw [pow_add,mul_assoc] at hb
  refine (add_le_add ha hb).trans_eq ?_
  rw [pow_succ]
  ring

theorem large (t : ℕ) (ht : 0 < t) :
    Size (Fin r) (512*t) t (2^(12*t)) := by
  intro U hu
  rw [pow_mul]
  refine (number (by omega : t ≤ U.card)).trans ?_
  exact binomial ht (by omega)

theorem small (t : ℕ) : Size (Fin r) (16*t) (8*t) (2^(16*t)) := by
  intro U hu
  exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_powerset,hu])

theorem pairs {L : Op} {R : A → Rel} {c t : ℕ} (hl : Bounded L)
    (ht : 0 < t) (hr : 16777216*t ≤ r) (hc : r ≤ c+7*t)
    (hd : Restricted L R c ((1/2:ℝ)^(42*t))) :
    |L (fun x ↦ if PairWalk.empty (R x) then 1 else 0)| ≤ (1/2:ℝ)^(2*t) := by
  have hh := twice hl (by positivity) hd
    (by decide : 0 < 2^15) (by decide : 0 < 2^5)
    (by omega : 512*t*2^15 ≤ r) (by omega : 16*t*2^5 ≤ 512*t)
    (large t ht) (small t) (by omega)
  have hi := cost_two (v := 5) (m := 8*t) (w := 16*t) (i := 42*t) (j := 17*t)
    (show (1/2:ℝ)^(42*t) ≤ _ from le_rfl) (by omega) (by omega)
  exact hh.trans (cost_two hi (by omega) (by omega))

end

end FormalProof4FHE.LWE.GSWOneCircular.OmittedSites
