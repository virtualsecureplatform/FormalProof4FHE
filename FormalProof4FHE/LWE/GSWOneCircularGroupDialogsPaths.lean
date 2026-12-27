import FormalProof4FHE.LWE.GSWOneCircularColumnProductsSecurity

/-! # Checking an adaptive sequence of answers one group at a time -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GroupDialogs

/-! ## Finite interactions with a separate answer budget for each group -/

section

variable {X I : Type}

/-- At each node the previous answers determine which group speaks
and which Boolean function of that group's input is requested. -/
inductive Tree (X I : Type) where
  | emit (p : Set.Icc (0:ℝ) 1)
  | ask (i : I) (f : X → Bool) (left right : Tree X I)

def eval : Tree X I → X → ℝ
  | .emit p, _ => p.val
  | .ask _ f t u, x => if f x then eval t x else eval u x

def Local (R : I → X → X → Prop) : Tree X I → Prop
  | .emit _ => True
  | .ask i f t u => (∀ x y, R i x y → f x = f y) ∧ Local R t ∧ Local R u

def Count [DecidableEq I] (i : I) : Tree X I → ℕ
  | .emit _ => 0
  | .ask j _ t u => (if j = i then 1 else 0) + max (Count i t) (Count i u)

/-- A path carries a final probability and one test per group.
Each test checks just that group's answers along the path. -/
structure Table (X I : Type) where
  Path : Type
  finite : Fintype Path
  weight : Path → Set.Icc (0:ℝ) 1
  check : Path → I → X → Bool

attribute [instance] Table.finite

variable [DecidableEq I]

def guard (i : I) (f : X → Bool) (a : Bool) (g : I → X → Bool) (j : I) (x : X) :=
  if j = i ∧ f x ≠ a then false else g j x

def join (i : I) (f : X → Bool) (t u : Table X I) : Table X I where
  Path := t.Path ⊕ u.Path
  finite := inferInstance
  weight := Sum.elim t.weight u.weight
  check := Sum.elim (fun p ↦ guard i f true (t.check p)) (fun p ↦ guard i f false (u.check p))

def collect : Tree X I → Table X I
  | .emit p => ⟨Unit,inferInstance,fun _ ↦ p,fun _ _ _ ↦ true⟩
  | .ask i f t u => join i f (collect t) (collect u)

def Fixed (R : I → X → X → Prop) (t : Table X I) :=
  ∀ p j x y, R j x y → t.check p j x = t.check p j y

theorem fixed {R : I → X → X → Prop} (t : Tree X I) (h : Local R t) : Fixed R (collect t) := by
  induction t with
  | emit p => exact fun _ _ _ _ _ ↦ rfl
  | ask i f t u ht hu =>
    obtain ⟨hf,hl,hr⟩ := h
    rw [collect]
    rintro (p|p) j x y he
    · by_cases hj : j = i
      · subst j
        simp [join,guard,hf x y he,ht hl p i x y he]
      simp [join,guard,hj,ht hl p j x y he]
    by_cases hj : j = i
    · subst j
      simp [join,guard,hf x y he,hu hr p i x y he]
    simp [join,guard,hj,hu hr p j x y he]

end

/-! ## Retaining the consistency checks from any subset of groups -/

section

variable {X I : Type}
local notation "Prob" => Set.Icc (0:ℝ) 1

noncomputable def flag (x : Bool) := if x then (1:ℝ) else 0

noncomputable def total (t : Table X I) (g : (Prob) → ℝ) (S : Finset I) (x : X) :=
  ∑ p, g (t.weight p) * ∏ i ∈ S, flag (t.check p i x)

variable [DecidableEq I]

theorem path (i : I) (f : X → Bool) (a : Bool) (h : I → X → Bool) (S : Finset I) (x : X) :
    (∏ j ∈ S, flag (guard i f a h j x)) =
      if i ∈ S ∧ f x ≠ a then 0 else ∏ j ∈ S, flag (h j x) := by
  split
  · rename_i he
    exact Finset.prod_eq_zero he.1 (by simp [flag,guard,he.2])
  rename_i he
  apply Finset.prod_congr rfl
  intro j hj
  have hn : ¬(j = i ∧ f x ≠ a) := fun hh ↦ he ⟨hh.1 ▸ hj,hh.2⟩
  rw [guard,ite_eq_right hn]

theorem branch (i : I) (f : X → Bool) (a : Bool) (t : Table X I) (g : (Prob) → ℝ)
    (S : Finset I) (x : X) :
    (∑ p, g (t.weight p) * ∏ j ∈ S, flag (guard i f a (t.check p) j x)) =
      if i ∈ S ∧ f x ≠ a then 0 else total t g S x := by
  by_cases he : i ∈ S ∧ f x ≠ a <;> simp [path,he,total]

theorem step (i : I) (f : X → Bool) (t u : Table X I) (g : (Prob) → ℝ)
    (S : Finset I) (x : X) :
    total (join i f t u) g S x =
      if i ∈ S then (if f x then total t g S x else total u g S x)
      else total t g S x + total u g S x := by
  rw [total]
  change (∑ p : t.Path ⊕ u.Path, g (Sum.elim t.weight u.weight p) *
    ∏ j ∈ S, flag (Sum.elim (fun p ↦ guard i f true (t.check p))
      (fun p ↦ guard i f false (u.check p)) p j x)) = _
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rw [branch,branch]
  by_cases hi : i ∈ S <;> cases f x <;> simp [hi]

theorem single (p : Prob) (g : (Prob) → ℝ) (S : Finset I) (x : X) :
    total (collect (.emit p)) g S x = g p := by
  change (∑ _ : Unit, g p * ∏ _j ∈ S, flag true) = _
  simp [flag]

variable [Fintype I]

theorem answer (t : Tree X I) (x : X) :
    total (collect t) Subtype.val Finset.univ x = eval t x := by
  induction t with
  | emit p => exact single p _ _ _
  | ask i f t u ht hu => simp only [collect,step,Finset.mem_univ,ite_true,ht,hu,eval]

theorem complement (t : Tree X I) (x : X) :
    total (collect t) (fun z ↦ 1 - z.val) Finset.univ x = 1 - eval t x := by
  induction t with
  | emit p => exact single p _ _ _
  | ask i f t u ht hu =>
    simp only [collect,step,Finset.mem_univ,ite_true,ht,hu,eval]
    split <;> rfl

theorem omitted (t : Tree X I) (i : I) (g : (Prob) → ℝ) (hg : ∀ p, g p ≤ 1) (x : X) :
    total (collect t) g (Finset.univ.erase i) x ≤ (2:ℝ)^Count i t := by
  induction t with
  | emit p =>
    rw [single,Count,pow_zero]
    exact hg p
  | ask j f t u ht hu =>
    have hl := ht.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (le_max_left _ (Count i u)))
    have hr := hu.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (le_max_right (Count i t) _))
    rw [collect,step,Count]
    by_cases he : j = i
    · subst j
      simpa [pow_add,two_mul] using add_le_add hl hr
    have hmem := Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩
    rw [ite_eq_left hmem,ite_eq_right he,zero_add]
    split
    · exact hl
    exact hr

end

end FormalProof4FHE.LWE.GSWOneCircular.GroupDialogs
