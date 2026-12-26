import FormalProof4FHE.LWE.GSWOneCircularNativeSliceSecurity

/-! # Short decision trees, bounded-width disjunctions and counting -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BooleanRestriction
open Prediction

section

variable {n w t L : ℕ}
local notation "Fn" => Bits n → Bool
local notation "SetN" => Finset (Fin n)

/-- The number of queries on every branch is strictly less than t. -/
inductive Short {n : ℕ} : ℕ → (Bits n → Bool) → Prop
  | leaf (t : ℕ) (b : Bool) : Short (t+1) (fun _ ↦ b)
  | branch {t : ℕ} (i : Fin n) {f g : Bits n → Bool}
      (h : Short t f) (k : Short t g) :
      Short (t+1) (fun x ↦ if x i then f x else g x)

theorem Short.mono {f : Fn} (h : Short t f) (hw : t ≤ w) : Short w f := by
  induction h generalizing w with
  | leaf _ b => cases w with
    | zero => omega
    | succ => exact .leaf _ b
  | branch i _ _ hf hg =>
    cases w with
    | zero => omega
    | succ => exact .branch i (hf (by omega)) (hg (by omega))

theorem Short.neg {f : Fn} (h : Short t f) : Short t (fun x ↦ !(f x)) := by
  induction h with
  | leaf => exact .leaf _ _
  | branch i _ _ hf hg =>
    convert Short.branch i hf hg using 1
    funext x
    by_cases hi : x i = true <;> simp [hi]

def plug (S : SetN) (b x : Bits n) : Bits n := fun i ↦ if i ∈ S then b i else x i

theorem read_set (S : SetN) {f : Fn}
    (h : ∀ b, Short (t - S.card) (f ∘ plug S b)) : Short t f := by
  induction S using Finset.induction_on generalizing t f with
  | empty =>
    have he : plug (n := n) ∅ (fun _ ↦ false) = id := by
      funext x i
      simp [plug]
    simpa [he] using h (fun _ ↦ false)
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi] at h
    cases t with
    | zero =>
      have hh := h (fun _ ↦ false)
      rw [Nat.zero_sub] at hh
      cases hh
    | succ t =>
      let g (c : Bool) (x : Bits n) := f (Function.update x i c)
      have hs (c : Bool) : Short t (g c) := by
        apply ih
        intro b
        convert h (Function.update b i c) using 1
        · omega
        · funext x
          apply congrArg f
          funext j
          by_cases he : j = i
          · subst j
            simp [plug]
          · simp [plug,he]
      convert Short.branch i (hs true) (hs false) using 1
      funext x
      cases he : x i <;> simp [g,← he]

abbrev Term (n : ℕ) := Finset (Fin n) × Bits n

def holds (C : Term n) (x : Bits n) := ∀ i ∈ C.1, x i = C.2 i

noncomputable def disjunction (T : Finset (Term n)) (x : Bits n) : Bool :=
  decide (∃ C ∈ T, holds C x)

def HasWidth (w : ℕ) (T : Finset (Term n)) := ∀ C ∈ T, C.1.card ≤ w

theorem certificate {f : Fn} (h : Short t f) (x : Bits n) :
    ∃ S : SetN, S.card < t ∧ ∀ y, (∀ i ∈ S, y i = x i) → f y = f x := by
  induction h with
  | leaf => exact ⟨∅,by simp,fun _ _ ↦ rfl⟩
  | @branch t i f g _ _ hf hg =>
    by_cases hi : x i = true
    · obtain ⟨S,hs,he⟩ := hf
      refine ⟨insert i S,lt_of_le_of_lt (Finset.card_insert_le _ _) (by omega),?_⟩
      intro y hy
      have hiy := hy i (Finset.mem_insert_self _ _)
      simp [hi,hiy,he y (fun j hj ↦ hy j (Finset.mem_insert_of_mem hj))]
    · obtain ⟨S,hs,he⟩ := hg
      refine ⟨insert i S,lt_of_le_of_lt (Finset.card_insert_le _ _) (by omega),?_⟩
      intro y hy
      have hiy := hy i (Finset.mem_insert_self _ _)
      simp [hi,hiy,he y (fun j hj ↦ hy j (Finset.mem_insert_of_mem hj))]

theorem represent {f : Fn} (h : ∀ x, f x = true → ∃ S : SetN, S.card ≤ w ∧
    ∀ y, (∀ i ∈ S, y i = x i) → f y = true) :
    ∃ T : Finset (Term n), HasWidth w T ∧ f = disjunction T := by
  let T := Finset.univ.filter fun C : Term n ↦ C.1.card ≤ w ∧ ∀ y, holds C y → f y = true
  refine ⟨T,fun _ hc ↦ (Finset.mem_filter.mp hc).2.1,?_⟩
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [disjunction,decide_eq_true_iff]
  constructor
  · intro hx
    obtain ⟨S,hs,he⟩ := h x hx
    exact ⟨(S,x),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,he⟩,fun _ _ ↦ rfl⟩
  · rintro ⟨C,hc,he⟩
    exact (Finset.mem_filter.mp hc).2.2 _ he

theorem disjoin_trees {m : ℕ} (f : Fin m → Fn) (h : ∀ j, Short w (f j)) :
    ∃ T, HasWidth w T ∧ (fun x ↦ decide (∃ j, f j x = true)) = disjunction T := by
  apply represent
  intro x hx
  obtain ⟨j,hj⟩ := of_decide_eq_true hx
  obtain ⟨S,hs,he⟩ := certificate (h j) x
  exact ⟨S,hs.le,fun y hy ↦ decide_eq_true ⟨j,(he y hy).trans hj⟩⟩

end

/-! ## Finite counts and the cost of a nonempty set of questions -/

section

variable {X I : Type} [Fintype X]

noncomputable def mass (P : X → Prop) := ∑ x, if P x then (1:ℝ) else 0

theorem mass_card (P : X → Prop) : mass P = (Fintype.card {x // P x} : ℝ) := by
  simp only [mass,Finset.sum_boole,Fintype.card_subtype]

theorem mass_nonneg (P : X → Prop) : 0 ≤ mass P := by rw [mass_card]; positivity

theorem mass_mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : mass P ≤ mass Q := by
  unfold mass
  apply Finset.sum_le_sum
  intro x _
  by_cases hp : P x
  · simp [hp,h x hp]
  · simp [hp]; split <;> norm_num

theorem mass_union {P : X → Prop} (T : Finset I) (Q : I → X → Prop)
    (h : ∀ x, P x → ∃ i ∈ T, Q i x) : mass P ≤ ∑ i ∈ T, mass (Q i) := by
  unfold mass
  rw [Finset.sum_comm (s := T)]
  apply Finset.sum_le_sum
  intro x _
  have hp (i : I) (_ : i ∈ T) : 0 ≤ (if Q i x then (1:ℝ) else 0) := by split <;> norm_num
  split
  next hx =>
    obtain ⟨i,hi,hq⟩ := h x hx
    simpa only [hq,ite_true] using Finset.single_le_sum hp hi
  · exact Finset.sum_nonneg hp

theorem mass_split {P Q R : X → Prop} (h : ∀ x, P x → Q x ∨ R x) :
    mass P ≤ mass Q + mass R := by
  rw [mass,mass,mass,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  specialize h x
  split_ifs <;> norm_num1
  tauto

theorem mass_disjoint {P Q R : X → Prop} (hp : ∀ x, P x → R x)
    (hq : ∀ x, Q x → R x) (hd : ∀ x, P x → ¬Q x) :
    mass P + mass Q ≤ mass R := by
  rw [mass,mass,mass,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  specialize hp x
  specialize hq x
  specialize hd x
  split_ifs <;> norm_num1
  all_goals tauto

theorem mass_injection [Fintype I] {P Q : X → Prop} (F : X → I → X)
    (hf : ∀ x, P x → ∀ i, Q (F x i))
    (hin : ∀ x y, P x → P y → ∀ i j, F x i = F y j → x = y ∧ i = j) :
    mass P * Fintype.card I ≤ mass Q := by
  let a : {x // P x} × I → {y // Q y} := fun p ↦ ⟨_,hf _ p.1.2 p.2⟩
  have ha : Function.Injective a := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    obtain ⟨he,hij⟩ := hin _ _ x.2 y.2 i j (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext he) hij
  have hc := Fintype.card_le_of_injective a ha
  rw [Fintype.card_prod] at hc
  rw [mass_card,mass_card]
  exact_mod_cast hc

theorem mass_map {P Q : X → Prop} (f : X → X) (hf : Function.Injective f)
    (h : ∀ x, P x → Q (f x)) : mass P ≤ mass Q := by
  simpa using mass_injection (P := P) (Q := Q) (fun x (_ : Unit) ↦ f x)
    (fun x hx _ ↦ h x hx) (fun _ _ _ _ _ _ he ↦ ⟨hf he,Subsingleton.elim _ _⟩)

theorem cost_power (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (h : x * n ≤ 1/2) :
    (1+x)^n ≤ 2 := by
  by_cases hn : n = 0
  · subst n
    norm_num
  have he : x ≤ 1/2 := (le_mul_of_one_le_right hx
    (show (1 : ℝ) ≤ n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)).trans h
  have hh : (1:ℝ)/2 ≤ (1-x)^n := by
    rw [sub_eq_add_neg]
    exact le_trans (by linarith : (1:ℝ)/2 ≤ 1 + n * (-x))
      (one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -x) n)
  have hp : (1+x)^n * (1/2) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by positivity) (by linarith)) (by nlinarith [sq_nonneg x])
  linarith

theorem nonempty_sum [DecidableEq I] (S : Finset I) {x : ℝ} (hx : 0 ≤ x) (h : x * S.card ≤ 1/2) :
    (∑ A ∈ S.powerset.erase ∅, x^A.card) ≤ 1 := by
  have he := Finset.prod_one_add (f := fun _ : I ↦ x) S
  simp only [Finset.prod_const] at he
  rw [← Finset.add_sum_erase _ _ (show ∅ ∈ S.powerset by simp)] at he
  rw [Finset.card_empty,pow_zero] at he
  linarith [cost_power S.card hx h]

end

end FormalProof4FHE.LWE.GSWOneCircular.BooleanRestriction
