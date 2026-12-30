import FormalProof4FHE.LWE.GSWOneCircularMajorityAgreementInterpolation

/-! # A binary polynomial correlation bound for disjoint majority blocks -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MajorityAgreement
open Finset

open MajorityBasis (maj Degree bits low twice mem_low)

/-! ## Counting the sets of permitted majority factors -/

section
variable {α : Type} [Fintype α] [DecidableEq α]

theorem half (p : Finset α → Prop) [Fintype {x // p x}]
    (h : ∀ x, p xᶜ ↔ ¬p x) :
    2 * Fintype.card {x // p x} = Fintype.card (Finset α) := by
  let e : {x // p x} ≃ {x // ¬p x} :=
    ⟨fun x ↦ ⟨x.valᶜ,fun hn ↦ (h x.val).mp hn x.property⟩,
     fun x ↦ ⟨x.valᶜ,(h x.val).mpr x.property⟩,
     fun _ ↦ Subtype.ext (compl_compl _),fun _ ↦ Subtype.ext (compl_compl _)⟩
  have he := Fintype.card_congr e
  rw [Fintype.card_subtype_compl] at he
  have := Fintype.card_subtype_le p
  omega

end

section
variable {m t : ℕ}
local notation "I" => Fin t
local notation "Tag" => Finset (Fin t)

theorem short_size (m : ℕ) :
    2 * Fintype.card (Short m) = Fintype.card (Finset (Fin (2*m+1))) := by
  refine half (fun a : Finset (Fin (2*m+1)) ↦ a.card ≤ m) (fun a ↦ ?_)
  rw [card_compl,Fintype.card_fin]
  omega

theorem short_exact (m : ℕ) : Fintype.card (Short m) = 4^m := by
  have hs := short_size m
  rw [Fintype.card_finset,Fintype.card_fin,pow_succ,pow_mul] at hs
  change 2 * Fintype.card (Short m) = 4^m * 2 at hs
  omega

def upper (d : ℕ) (a : Short m) : ℕ := if a.val.card + 2*d ≤ m then 0 else 1

def count (d m : ℕ) := ∑ a : Short m, upper d a

theorem tags (d : ℕ) (A : I → Short m) :
    2 * Fintype.card {S : Tag // allowed d (forget A) S} ≤
      Fintype.card (Tag) * (1 + ∏ i, upper d (A i)) := by
  by_cases h : (low d (forget A)).Nonempty
  · have hb (S : Tag) : allowed d (forget A) S ↔ (low d (forget A)).min' h ∉ S :=
      ⟨fun hh ↦ hh h,fun hh _ ↦ hh⟩
    have he := half (allowed d (forget A)) fun S ↦ by rw [hb,hb,mem_compl]
    exact he.le.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hu : ∏ i, upper d (A i) = 1 := by
    refine prod_eq_one fun i _ ↦ ?_
    have hn : ¬(A i).val.card + 2*d ≤ m :=
      fun he ↦ h ⟨i,(mem_low d (forget A) i).mpr he⟩
    exact ite_eq_right hn
  have hc := Fintype.card_subtype_le (allowed d (forget A))
  rw [hu]
  omega

end

/-! ## The exceptional fraction is a power of one binomial tail -/

section
variable {m t : ℕ}
local notation "K" => ZMod 2
local notation "Point" => Fin t → Finset (Fin (2*m+1))

theorem index_bound (d m t : ℕ) :
    2 * Fintype.card (Indices d m t) ≤ 2^t * (4^m : ℕ)^t + 2^t * (count d m)^t := by
  have he : (∑ A : Fin t → Short m, ∏ i, upper d (A i)) = count d m ^ t := by
    have hh := Fintype.prod_sum (ι := Fin t) (κ := fun _ ↦ Short m) (fun _ a ↦ upper d a)
    simpa only [prod_const,card_univ,Fintype.card_fin,count] using hh.symm
  unfold Indices
  rw [Fintype.card_sigma,mul_sum]
  refine (sum_le_sum fun A _ ↦ tags d A).trans ?_
  rw [← mul_sum,sum_add_distrib,he]
  simp only [sum_const,card_univ,Fintype.card_pi_const,short_exact,Fintype.card_finset,
    Fintype.card_fin,smul_eq_mul,mul_one,mul_add,le_refl]

theorem size (m t : ℕ) :
    Fintype.card (Fin t → Finset (Fin (2*m+1))) = 2^t * (4^m : ℕ)^t := by
  rw [Fintype.card_pi_const,← short_size,short_exact,mul_pow]

theorem agree {d : ℕ} {f : (Point) → K} (hf : Degree (bits m t) d f) :
    2 * Fintype.card {X // parity X = f X} ≤ Fintype.card (Point) + 2^t * (count d m)^t := by
  let E := {X // parity X = f X}
  have hh := dimension (fun x : E ↦ x.val) Subtype.val_injective hf (fun x ↦ x.property)
  rw [size]
  exact (Nat.mul_le_mul_left _ hh).trans (index_bound d m t)

end

/-! ## Exponential correlation bound for the XOR of majorities -/

section
variable {m t : ℕ}
local notation "K" => ZMod 2
local notation "Point" => Fin t → Finset (Fin (2*m+1))
local notation "Tag" => Finset (Fin t)

def sign (z : K) : ℝ := if z = 0 then 1 else -1

theorem sign_mul (z u : K) :
    sign z * sign u = 2 * (if z = u then (1:ℝ) else 0) - 1 := by
  have h : ∀ v : K, v = 0 ∨ v = 1 := by decide
  rcases h z with rfl|rfl <;> rcases h u with rfl|rfl <;> norm_num [sign]

theorem sign_add (z u : K) : sign (z+u) = sign z * sign u := by
  have h : ∀ v : K, v = 0 ∨ v = 1 := by decide
  rcases h z with rfl|rfl <;> rcases h u with rfl|rfl <;> norm_num [sign,twice]
  decide

theorem signs (X : Point) : sign (parity X) = ∏ i, sign (maj (X i)) := by
  suffices h : ∀ S : Tag, sign (∑ i ∈ S, maj (X i)) = ∏ i ∈ S, sign (maj (X i)) from h _
  intro S
  induction S using Finset.induction_on with
  | empty => simp [sign]
  | @insert i S hi ih => rw [sum_insert hi,sign_add,ih,prod_insert hi]

noncomputable def rate (d m : ℕ) := (count d m : ℝ)/4^m

theorem nonneg (d m : ℕ) : 0 ≤ rate d m := by unfold rate; positivity

theorem upper_bound {d : ℕ} {f : (Point) → K} (hf : Degree (bits m t) d f) :
    (𝔼 X, sign (parity X) * sign (f X)) ≤ rate d m ^ t := by
  have hh : 2 * (Fintype.card {X // parity X = f X} : ℝ) ≤
      Fintype.card (Point) + 2^t * (count d m:ℝ)^t := by exact_mod_cast agree hf
  rw [Fintype.card_subtype] at hh
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity)]
  simp only [sign_mul,sum_sub_distrib,← mul_sum,sum_boole,sum_const,card_univ,nsmul_eq_mul,mul_one]
  have he : rate d m^t * (Fintype.card (Point) : ℝ) = 2^t * (count d m:ℝ)^t := by
    rw [size,rate,div_pow]
    push_cast
    field_simp
  rw [he]
  linarith only [hh]

theorem correlation {d : ℕ} {f : (Point) → K} (hf : Degree (bits m t) d f) :
    |𝔼 X, sign (parity X) * sign (f X)| ≤ rate d m ^ t := by
  have hh := upper_bound (Degree.plus hf (.const d 1))
  simp only [sign_add,show sign 1 = -1 by simp [sign],mul_neg,mul_one,Finset.expect_neg_distrib] at hh
  exact abs_le.mpr ⟨neg_le.mp hh,upper_bound hf⟩

end

/-! ## A binomial bound for the exceptional fraction -/

section
variable {m t : ℕ}

theorem maximum (m r : ℕ) : (2*m+1).choose r ≤ 2*m.centralBinom := by
  have h (i : ℕ) : (2*m).choose i ≤ m.centralBinom := by
    simpa only [Nat.centralBinom_eq_two_mul_choose,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      using Nat.choose_le_middle i (2*m)
  cases r with
  | zero =>
    have := h 0
    simp only [Nat.choose_zero_right] at *
    omega
  | succ r =>
    rw [Nat.choose_succ_succ,two_mul m.centralBinom]
    exact Nat.add_le_add (h _) (h _)

theorem count_bound (d m : ℕ) : count d m ≤ 4*d*m.centralBinom := by
  let V := {a : Short m // ¬ a.val.card + 2*d ≤ m}
  have he : count d m = Fintype.card V := by
    unfold count V
    rw [Fintype.card_subtype]
    simpa only [upper,ite_not,Nat.cast_id] using
      sum_boole (R := ℕ) (fun a : Short m ↦ ¬a.val.card+2*d ≤ m) univ
  let U := Σ j : Fin (2*d), {x : Finset (Fin (2*m+1)) // x.card = m-j.val}
  let e : V → U := fun a ↦ ⟨⟨m-a.val.val.card,by have := a.property; have := a.val.property; omega⟩,
    a.val.val,by have := a.val.property; simp only; omega⟩
  have hi : Function.Injective e := by
    intro a b h
    exact Subtype.ext (Subtype.ext (congrArg (fun x : U ↦ x.2.val) h))
  rw [he]
  refine (Fintype.card_le_of_injective e hi).trans ?_
  unfold U
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin (2*d), 2*m.centralBinom := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [Fintype.card_finset_len,Fintype.card_fin]
      exact maximum _ _
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]; ring

end

/-! ## An elementary correlation estimate independent of the number of blocks -/

section

theorem central_upper (m : ℕ) : (m+1)*m.centralBinom^2 ≤ (4^m)^2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (m+1)^2 by positivity)
    calc
      _ = (m+2)*((m+1)*(m+1).centralBinom)^2 := by ring
      _ = ((m+2)*4*(2*m+1)^2)*m.centralBinom^2 := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ (16*(m+1)^3)*m.centralBinom^2 := by apply Nat.mul_le_mul_right; nlinarith
      _ = 16*(m+1)^2*((m+1)*m.centralBinom^2) := by ring
      _ ≤ 16*(m+1)^2*(4^m)^2 := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem central_lower (m : ℕ) : (4^m)^2 ≤ (4*m+1)*m.centralBinom^2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (m+1)^2 by positivity)
    calc
      _ = 16*(m+1)^2*(4^m)^2 := by ring
      _ ≤ 16*(m+1)^2*((4*m+1)*m.centralBinom^2) := Nat.mul_le_mul_left _ ih
      _ = (16*(m+1)^2*(4*m+1))*m.centralBinom^2 := by ring
      _ ≤ ((4*(m+1)+1)*4*(2*m+1)^2)*m.centralBinom^2 := by apply Nat.mul_le_mul_right; nlinarith
      _ = (4*(m+1)+1)*((m+1)*(m+1).centralBinom)^2 := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ = _ := by ring

theorem estimate (d m : ℕ) : (m+1:ℝ) * rate d m ^ 2 ≤ (4*(d:ℝ))^2 := by
  have he : (m+1)*(count d m)^2 ≤ (4*d)^2*(4^m)^2 := by
    calc
      _ ≤ (m+1)*(4*d*m.centralBinom)^2 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (count_bound d m) _)
      _ = (4*d)^2*((m+1)*m.centralBinom^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (central_upper m)
  rw [rate,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact_mod_cast he

end

end FormalProof4FHE.LWE.GSWOneCircular.MajorityAgreement
