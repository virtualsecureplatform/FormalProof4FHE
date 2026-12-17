import FormalProof4FHE.LWE.GSWOneCircularSwitchActive

/-! # Squared mass weighted by the number of required secret bits -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active.Energy
open GSWSampling Restriction Prediction Extrapolate Interaction Layers.Paired
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {n k : ℕ}

def mark (U : Groups n) (s : Bits n) : ℝ := if U ⊆ ones s then 1 else 0

theorem probability (U : Groups n) :
    (2:ℝ)^U.card * (𝔼 s, (mark U s)^2) = 1 := by
  let e : Groups n ≃ Bits n :=
    ⟨fun S i ↦ decide (i ∈ Sᶜ),fun s ↦ (ones s)ᶜ,
      by intro S; ext; simp [ones],by intro s; funext i; simp [ones]⟩
  have he (S : Groups n) : (mark U (e S))^2 = if S ⊆ Uᶜ then 1 else 0 := by
    have hi : ones (e S) = Sᶜ := by ext; simp [ones,e]
    have hu : U ⊆ Sᶜ ↔ S ⊆ Uᶜ := by
      simp only [Finset.subset_iff,Finset.mem_compl]
      exact forall_congr' fun _ ↦ ⟨fun h i j ↦ h j i,fun h i j ↦ h j i⟩
    simp only [mark,hi,hu]
    split <;> simp
  have hs : Finset.univ.filter (fun S : Groups n ↦ S ⊆ Uᶜ) = Uᶜ.powerset := by ext; simp
  rw [Fintype.expect_eq_sum_div_card,← e.sum_comp (fun s ↦ (mark U s)^2)]
  simp only [he,← Finset.sum_filter,hs,Finset.sum_const,nsmul_eq_mul,mul_one,
    Finset.card_powerset,Finset.card_compl,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  rw [← mul_div_assoc,← pow_add,Nat.add_sub_of_le (by simpa using Finset.card_le_univ U),
    div_self (by positivity)]

variable (D : ViewObserver k)

def owners (z : Flags n) := used (lower _) Parity.emptyBits z

noncomputable def part (s : Bits (dimension k)) (a : Flags (dimension k)) :=
  if ceiling (k+1) < (ones s).card then 0 else conditional D s a

theorem point (z : Flags (dimension k)) :
    (2:ℝ)^(owners z).card * (coefficient (typical D) z)^2 ≤
      𝔼 s, (coefficient (part D s) z)^2 := by
  have he : coefficient (typical D) z =
      𝔼 s, mark (owners z) s * coefficient (part D s) z := by
    change coefficient (fun a ↦ 𝔼 s, part D s a) z = _
    unfold coefficient
    simp only [Finset.mul_expect]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    by_cases h : owners z ⊆ ones s
    · simp [mark,h]
    · have hz : coefficient (part D s) z = 0 := by
        by_cases hs : ceiling (k+1) < (ones s).card
        · simp [coefficient,part,hs]
        · simpa only [part,ite_eq_right hs,coefficient] using vanish D s z h
      simp only [mark,ite_eq_right h,zero_mul]
      rw [Finset.expect_const Finset.univ_nonempty]
      exact hz
  rw [he]
  refine (mul_le_mul_of_nonneg_left (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (mark (owners z)) (fun s ↦ coefficient (part D s) z)) (by positivity)).trans_eq ?_
  rw [← mul_assoc,probability,one_mul]

noncomputable def total :=
  ∑ z, (2:ℝ)^(owners z).card * (coefficient (typical D) z)^2

theorem bound : total D ≤ 𝔼 a, 𝔼 s, |conditional D s a| := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun z _ ↦ point D z).trans ?_
  rw [← Finset.expect_sum_comm,Finset.expect_comm (f := fun a s ↦ |conditional D s a|)]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have he : (∑ z, (coefficient (part D s) z)^2) = 𝔼 a, (part D s a)^2 := by
    simp only [coefficient,Fintype.expect_eq_sum_div_card]
    exact SearchFiber.parseval _
  rw [he]
  refine Finset.expect_le_expect fun a _ ↦ ?_
  unfold part
  split
  · simp
  · rw [← sq_abs,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (bounded D s a)

theorem exchange {T S W B : Type} [Fintype T] [Fintype S] [Fintype W] [Fintype B]
    [Nonempty W] [Nonempty B] (f : T → S → W → B → ℝ) {b : ℝ}
    (h : ∀ w a, (𝔼 t, 𝔼 s, |f t s w a|) ≤ b) :
    (𝔼 t, 𝔼 s, |𝔼 w, 𝔼 a, f t s w a|) ≤ b := by
  refine le_trans (Finset.expect_le_expect fun _ _ ↦
    Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _) ?_
  have he (t : T) : (𝔼 s, 𝔼 w, |𝔼 a, f t s w a|) = 𝔼 w, 𝔼 s, |𝔼 a, f t s w a| :=
    Finset.expect_comm _ _ _
  simp only [he]
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun w _ ↦ ?_
  refine le_trans (Finset.expect_le_expect fun _ _ ↦
    Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _) ?_
  have hi (t : T) : (𝔼 s, 𝔼 a, |f t s w a|) = 𝔼 a, 𝔼 s, |f t s w a| := Finset.expect_comm _ _ _
  simp only [hi]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun a _ ↦ h w a

theorem randomized (e : LayoutAt cubic k) {b : ℝ}
    (h : Controlled (native k) (publicSamples k) e (fresh k) D b)
    (a : Flags (dimension k)) :
    (𝔼 t : Bits (cubic k), 𝔼 s, |conditional D s
      (toggle a (join e Bool (t,Parity.emptyBits)))|) ≤ b := by
  let g := native k
  let p := publicSamples k
  let u := whole (dimension k)
  have he (v s : Bits (dimension k)) (w : Bits (dimension k - dimension k))
      (B : Masks (modulus k) (dimension k - dimension k) (errorCount g (dimension k) p)) :
      Switch.response (toggle a v) g p u (fresh k) D Parity.emptyBits s w B =
        sensitivity g p D u (fresh k) (pad u (correction g p u w) + exterior g p u w B)
          (plan a g p u (Parity.combine s v) - correction g p u w) s := by
    rw [← Switch.shift]
    have hi : Parity.combine s (Parity.combine s v) = v := by funext i; simp [Parity.combine]
    simp only [hi,Switch.response,noop]
  unfold conditional
  apply exchange
  intro w B
  have hh (t : Bits (cubic k)) (s : Bits (dimension k)) := he (join e Bool (t,Parity.emptyBits)) s w B
  simp only [g,p,u] at hh
  simp only [hh]
  exact diagonal g p e (fresh k) D h _ (fun y ↦ plan a g p u y - correction g p u w)
    Parity.emptyBits

theorem estimate (e : LayoutAt cubic k) {b : ℝ}
    (h : Controlled (native k) (publicSamples k) e (fresh k) D b) : total D ≤ b := by
  let R := fun a ↦ 𝔼 s, |conditional D s a|
  have he (t : Bits (cubic k)) : (𝔼 a, R a) =
      𝔼 a, R (toggle a (join e Bool (t,Parity.emptyBits))) := by
    let v := join e Bool (t,Parity.emptyBits)
    refine Fintype.expect_equiv (Parity.flipBy (toggle Parity.emptyBits v)) _ _ fun a ↦ ?_
    apply congrArg R
    funext i
    simp [Parity.flipBy,Parity.combine,toggle,Parity.emptyBits,v,Bool.xor_left_comm]
  refine (bound D).trans ?_
  change (𝔼 a, R a) ≤ b
  rw [← Finset.expect_const (s := (Finset.univ : Finset (Bits (cubic k))))
    Finset.univ_nonempty (𝔼 a, R a)]
  refine le_trans (Finset.expect_le_expect fun t _ ↦ (he t).le) ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun a _ ↦ randomized D e h a

theorem negligible_total {P : Polynomial ℕ} (hl : Hard cubic)
    (L : ∀ k, ViewObserver k) (hd : Small L P) :
    negligible (fun k ↦ ENNReal.ofReal (total (L k))) := by
  obtain ⟨ε,hε,h⟩ := uniform_menu P 1 hl
  refine negligible_of_le ?_ hε
  intro k
  apply ENNReal.ofReal_le_ofReal
  refine estimate _ (Prefix.splitAt (fits k)) ?_
  intro a T
  exact h k _ (hd k) _ (fun _ ↦ a) (fun _ ↦ T) (fun _ ↦ ⟨0,by simp⟩)

theorem test_bound (S : Finset (Flags (dimension k))) (v : Flags (dimension k) → ℝ) :
    (∑ z ∈ S, coefficient (typical D) z * v z)^2 ≤
      total D * ∑ z ∈ S, (v z)^2 / (2:ℝ)^(owners z).card := by
  let w := fun z : Flags (dimension k) ↦ Real.sqrt ((2:ℝ)^(owners z).card)
  have hw (z) : w z ^ 2 = (2:ℝ)^(owners z).card := Real.sq_sqrt (by positivity)
  have hp (z) : 0 < w z := by unfold w; positivity
  have he (z) : coefficient (typical D) z * v z =
      (w z * coefficient (typical D) z) * (v z / w z) := by
    have := hp z
    field_simp
  simp_rw [he]
  refine (Finset.sum_mul_sq_le_sq_mul_sq S (fun z ↦ w z * coefficient (typical D) z)
    (fun z ↦ v z / w z)).trans ?_
  simp only [mul_pow,div_pow,hw]
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ S) fun _ _ _ ↦ by positivity) (by positivity)

theorem negligible_test {P : Polynomial ℕ} (hl : Hard cubic)
    (L : ∀ k, ViewObserver k) (hd : Small L P)
    (S : ∀ k, Finset (Flags (dimension k))) (v : ∀ k, Flags (dimension k) → ℝ)
    (N : Polynomial ℕ)
    (hv : ∀ k, (∑ z ∈ S k, (v k z)^2 / (2:ℝ)^(owners z).card) ≤ ((N.eval k : ℕ) : ℝ)) :
    negligible (fun k ↦ ENNReal.ofReal
      ((∑ z ∈ S k, coefficient (typical (L k)) z * v k z)^2)) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul (negligible_total hl L hd) N)
  intro k
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),mul_comm _ (total _)]
  exact ENNReal.ofReal_le_ofReal ((test_bound _ _ _).trans
    (mul_le_mul_of_nonneg_left (hv k) (by unfold total; positivity)))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active.Energy
