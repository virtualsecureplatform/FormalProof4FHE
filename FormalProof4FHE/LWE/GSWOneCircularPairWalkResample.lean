import FormalProof4FHE.LWE.GSWOneCircularWalkFilterEstimate

/-! # Removing one coordinate costs half the mean squared displacement -/

open Filter
open scoped BigOperators Classical FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.PairWalk

open WalkFilter (mass pairing Contracts)
open Function (update)

/-! ## Resampling one position in a list of indices -/

section

variable {r h : ℕ} [NeZero r] [NeZero h]
local notation "Letter" => Fin r
local notation "Place" => Fin h
local notation "State" => Fin h → Fin r
local notation "FieldA" => (Fin h → Fin r) → ℝ

def swap (u : Place) (p : (State) × Letter) := (update p.1 u p.2,p.1 u)

omit [NeZero r] [NeZero h] in
theorem twice (u : Place) : Function.Involutive (swap (r := r) u) := by
  rintro ⟨x,a⟩
  simp [swap]

omit [NeZero r] [NeZero h] in
theorem exchange (u : Place) (f : (State) → Letter → ℝ) :
    (𝔼 x, 𝔼 a, f x a) = 𝔼 x, 𝔼 a, f (update x u a) (x u) := by
  have he := Fintype.expect_equiv ((twice (r := r) u).toPerm _)
    (fun p ↦ f p.1 p.2) (fun p ↦ f (update p.1 u p.2) (p.1 u)) (fun p ↦ by
      change f p.1 p.2 = f (swap u (swap u p)).1 (swap u (swap u p)).2
      rw [twice u p])
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at he
  exact he

noncomputable def atSite (u : Place) (f : FieldA) (x : State) :=
  𝔼 a : Letter, f (update x u a)

noncomputable def walk (f : FieldA) (x : State) := 𝔼 u, atSite u f x

omit [NeZero r] [NeZero h] in
theorem self (u : Place) (f g : FieldA) :
    pairing (atSite u f) g = pairing (atSite u g) f := by
  unfold pairing atSite
  simp only [Finset.expect_mul]
  rw [exchange u]
  simp only [Function.update_idem,Function.update_eq_self]
  exact Finset.expect_congr rfl fun _ _ ↦ Finset.expect_congr rfl fun _ _ ↦ mul_comm _ _

omit [NeZero h] in
theorem project (u : Place) (f : FieldA) : atSite u (atSite u f) = atSite u f := by
  funext x
  unfold atSite
  simp only [Function.update_idem,Finset.expect_const Finset.univ_nonempty]

omit [NeZero r] [NeZero h] in
theorem pull (f g : FieldA) :
    pairing (walk f) g = 𝔼 u, pairing (atSite u f) g := by
  unfold pairing walk
  simp_rw [Finset.expect_mul]
  rw [Finset.expect_comm]

omit [NeZero r] [NeZero h] in
theorem symm : WalkFilter.Symmetric (walk (r := r) (h := h)) := by
  intro f g
  rw [pull,pull]
  exact Finset.expect_congr rfl fun _ _ ↦ self _ _ _

end

/-! ## Squared displacement controls the loss in a single step -/

section

variable {r h : ℕ} [NeZero r] [NeZero h]
local notation "Letter" => Fin r
local notation "Place" => Fin h
local notation "State" => Fin h → Fin r
local notation "FieldA" => (Fin h → Fin r) → ℝ

noncomputable def move (f : FieldA) (x : State) (u : Place) (a : Letter) :=
  (f (update x u a) - f x)^2

noncomputable def cost (f : FieldA) (x : State) := 𝔼 u, 𝔼 a, move f x u a

noncomputable def bill (f : FieldA) := 𝔼 x, cost f x

omit [NeZero r] [NeZero h] in
theorem nonneg (f : FieldA) (x : State) : 0 ≤ cost f x :=
  Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _

omit [NeZero h] in
theorem variance (u : Place) (f : FieldA) :
    (𝔼 x, 𝔼 a, move f x u a) = 2 * (mass f - pairing (atSite u f) f) := by
  have ht : (𝔼 x, 𝔼 a : Letter, (f (update x u a))^2) = mass f := by
    rw [exchange u]
    simp only [Function.update_idem,Function.update_eq_self,
      Finset.expect_const Finset.univ_nonempty,mass]
  simp only [move,sub_sq,Finset.expect_add_distrib,Finset.expect_sub_distrib,ht,
    Finset.expect_const Finset.univ_nonempty,mul_assoc (2:ℝ),← Finset.expect_mul,← Finset.mul_expect]
  unfold mass pairing atSite
  ring

theorem balance (f : FieldA) : bill f = 2 * (mass f - pairing (walk f) f) := by
  rw [bill,pull]
  unfold cost
  rw [Finset.expect_comm]
  simp only [variance,← Finset.mul_expect,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty]

omit [NeZero h] in
theorem norm_eq (f : FieldA) (u : Place) :
    mass (atSite u f) = pairing (atSite u f) f := by
  have he := self u f (atSite u f)
  rw [project] at he
  simpa only [mass,pairing,sq] using he

theorem lower (f : FieldA) : mass (walk f) ≤ pairing (walk f) f := by
  have hv : 0 ≤ 𝔼 u, mass (fun x ↦ atSite u f x - walk f x) :=
    Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  simp only [WalkFilter.diff,norm_eq,Finset.expect_add_distrib,Finset.expect_sub_distrib,
    ← Finset.mul_expect,← pull,Finset.expect_const Finset.univ_nonempty] at hv
  have hm : pairing (walk f) (walk f) = mass (walk f) := by simp [pairing,mass,sq]
  linarith only [hm,hv]

theorem loss (f : FieldA) : 2*mass (walk f) + bill f ≤ 2*mass f := by
  rw [balance]
  linarith only [lower f]

end

end FormalProof4FHE.LWE.GSWOneCircular.PairWalk
