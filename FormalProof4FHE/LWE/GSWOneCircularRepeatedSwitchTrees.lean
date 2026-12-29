import FormalProof4FHE.LWE.GSWOneCircularFiberProbeSecurity

/-! # Repeated restrictions and adaptive tests on polynomially many outputs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RepeatedSwitch
open Prediction
open BooleanRestriction (Short run run_wiring Rho Tape cascade miss miss_bounds)
open BooleanRestriction (mean_cons cascade_cons switch_mean bad)
open SharedLayers (Simple Circuit)

/-! ## Compressing the remaining decision trees by further restrictions -/

section

variable {X : Type} {n u d m a t r L : ℕ}
local notation "wire" => X → Bool
local notation "Fn" => Bits n → Bool
local notation "State" => Rho n L
local notation "prob" => (1/2:ℝ)^r

theorem shrink {f : Fn} (hf : Short t f) (hl : 0 < L) (hw : 8*t ≤ L) (r : ℕ) :
    (𝔼 ρ : State, miss r (f ∘ run ρ)) ≤ (1/2:ℝ)^r := by
  obtain ⟨T,ht,he⟩ := BooleanRestriction.represent
    (fun x (hx : f x = true) ↦ by
      obtain ⟨S,hs,hh⟩ := BooleanRestriction.certificate hf x
      exact ⟨S,hs.le,fun y h ↦ (hh y h).trans hx⟩)
  rw [he]
  refine le_trans (Finset.expect_le_expect fun ρ _ ↦ ?_) (switch_mean hl hw r T ht)
  by_cases hh : Short r (BooleanRestriction.disjunction T ∘ run ρ) <;> simp [bad,miss,hh]

theorem contract (f : Fn) (hl : 0 < L) (hw : 8*t ≤ L) (hr : r ≤ t) :
    (𝔼 ρ : State, miss r (f ∘ run ρ)) ≤
      prob * miss r f + (1-prob) * miss t f := by
  by_cases ht : Short t f
  · rw [show miss t f = 0 from ite_eq_left ht,mul_zero,add_zero]
    by_cases hs : Short r f
    · have he (ρ : State) : Short r (f ∘ run ρ) := hs.pull (run_wiring _)
      simp [miss,hs,he]
    · simpa only [miss,ite_eq_right hs,mul_one] using shrink ht hl hw r
  · have hs : ¬Short r f := fun h ↦ ht (h.mono hr)
    rw [show miss t f = 1 from ite_eq_right ht,show miss r f = 1 from ite_eq_right hs,
      mul_one,mul_one,add_sub_cancel]
    exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦ (miss_bounds _ _).2

theorem repeat_bound (f : Fn) (hl : 0 < L) (hw : 8*t ≤ L) (hr : r ≤ t) (d a : ℕ) :
    (𝔼 ρ : Tape n L (d+a), miss r (f ∘ cascade ρ)) ≤
      prob^a + (𝔼 ρ : Tape n L d, miss t (f ∘ cascade ρ)) := by
  induction a with
  | zero =>
    rw [pow_zero]
    exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦
      (miss_bounds _ _).2.trans (le_add_of_nonneg_right
        (Finset.expect_nonneg fun _ _ ↦ (miss_bounds _ _).1))
  | succ a ih =>
    rw [Nat.add_succ,mean_cons]
    simp only [cascade_cons,← Function.comp_assoc]
    refine (Finset.expect_le_expect fun ρ _ ↦ contract (f ∘ cascade ρ) hl hw hr).trans ?_
    rw [Finset.expect_add_distrib,← Finset.mul_expect,← Finset.mul_expect]
    have ht : (𝔼 ρ : Tape n L (d+a), miss t (f ∘ cascade ρ)) ≤
        (𝔼 ρ : Tape n L d, miss t (f ∘ cascade ρ)) := by
      clear ih
      induction a with
      | zero => exact le_rfl
      | succ a ih =>
        rw [Nat.add_succ,mean_cons]
        simp only [cascade_cons,← Function.comp_assoc]
        refine le_trans (Finset.expect_le_expect fun ρ _ ↦
          Finset.expect_le Finset.univ_nonempty fun τ _ ↦ ?_) ih
        by_cases he : Short t (f ∘ cascade ρ)
        · exact (ite_eq_left (he.pull (run_wiring τ))).le.trans (miss_bounds _ _).1
        rw [show miss t (f ∘ cascade ρ) = 1 from ite_eq_right he]
        exact (miss_bounds _ _).2
    have hp : 0 ≤ 1-prob := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    exact (add_le_add (mul_le_mul_of_nonneg_left ih (by positivity))
      (mul_le_mul_of_nonneg_left ht hp)).trans_eq (by ring)

open BooleanRestriction (sample sample_miss enough_frequent xor_wiring)
variable {W : Set (X → Bool)} {θ : Bits n → X}

noncomputable def cost (u m d t r a : ℕ) :=
  (1/2:ℝ)^(r*a) + d * (m * (1/2:ℝ)^t) + u * (1/2:ℝ)^t

theorem circuit (hn : u ≤ n) (hsize : u * ((2*L+1)^(d+a) * t) ≤ n)
    (hl : 0 < L) (hw : 8*t ≤ L) (ht : 2 ≤ t) (hr : r ≤ t) (hs : Simple t W θ)
    {f : wire} (hc : Circuit W m d f) :
    (𝔼 p : Bits n × Tape n L (d+a), miss r ((f ∘ θ) ∘ sample hn p)) ≤ cost u m d t r a := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro s _
  refine le_trans (Finset.expect_le_expect fun ρ _ ↦ sample_miss hn (f ∘ θ) s ρ) ?_
  rw [Finset.expect_add_distrib,cost,pow_mul]
  have hh : Simple t W (θ ∘ Parity.combine s) := fun g hg ↦ (hs g hg).pull (xor_wiring s)
  exact add_le_add ((repeat_bound _ hl hw hr d a).trans (add_le_add le_rfl
    (SharedLayers.circuit hl hw ht hh hc))) (enough_frequent hsize)

noncomputable def failure (r : ℕ) (S : Fin m → Bits n → Bool) :=
  if ∀ j, Short r (S j) then (0:ℝ) else 1

theorem family (hn : u ≤ n) (hsize : u * ((2*L+1)^(d+a) * t) ≤ n)
    (hl : 0 < L) (hw : 8*t ≤ L) (ht : 2 ≤ t) (hr : r ≤ t) (hs : Simple t W θ)
    {c : ℕ} (f : Fin c → X → Bool) (hc : ∀ i, Circuit W m d (f i)) :
    (𝔼 p : Bits n × Tape n L (d+a), failure r (fun i ↦ (f i ∘ θ) ∘ sample hn p)) ≤
      c * cost u m d t r a := by
  calc
    _ ≤ 𝔼 p : Bits n × Tape n L (d+a), ∑ i, miss r ((f i ∘ θ) ∘ sample hn p) := by
      apply Finset.expect_le_expect
      intro p _
      unfold failure
      split
      · exact Finset.sum_nonneg fun _ _ ↦ (miss_bounds _ _).1
      next h =>
        push Not at h
        obtain ⟨i,hi⟩ := h
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun j ↦ miss r ((f j ∘ θ) ∘ sample hn p))
          (fun _ _ ↦ (miss_bounds _ _).1) (Finset.mem_univ i))
        exact (ite_eq_right hi).symm.le
    _ ≤ ∑ _ : Fin c, cost u m d t r a := by
      rw [Finset.expect_sum_comm]
      exact Finset.sum_le_sum fun i _ ↦ circuit hn hsize hl hw ht hr hs (hc i)
    _ = _ := by simp

/-- Each branch adds at most one to the binary degree. -/
theorem degree {f : Fn} (h : Short r f) : NativeCube.Degree r f := by
  induction h with
  | leaf => exact .constant _ _
  | @branch r i f g _ _ hf hg =>
    convert NativeCube.Degree.add (NativeCube.Degree.mul i (.add hf hg))
      (NativeCube.raise_degree hg) using 1
    funext x
    cases x i <;> cases f x <;> cases g x <;> rfl

end

/-! ## Adaptive binary polynomial tests on the compressed outputs -/

section

variable {X : Type} {n u d m a t r L : ℕ}
local notation "Fn" => Bits n → Bool

open NativeCube (Degree Tree raise_degree)
variable {v b c : ℕ}

theorem increase {f : Fn} (h : Degree t f) (ht : t ≤ r) : Degree r f := by
  induction r,ht using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact raise_degree ih

theorem product {f g : Fn} (hf : Degree t f) (hg : Degree r g) :
    Degree (t+r) (fun x ↦ f x && g x) := by
  induction hf with
  | constant t z =>
    cases z
    · simp only [Bool.false_and]
      exact .constant _ _
    · simp only [Bool.true_and]
      exact increase hg (by omega)
  | @add t f h _ _ ih jh =>
    convert Degree.add ih jh using 1
    funext x
    dsimp only
    cases f x <;> cases h x <;> cases g x <;> rfl
  | @mul t i f _ ih =>
    rw [Nat.succ_add]
    simp only [Bool.and_assoc]
    exact Degree.mul i ih

def bundle (g : Fin c → Fn) (x : Bits n) : Bits c := fun i ↦ g i x

variable {g : Fin c → Bits n → Bool} (hg : ∀ i, Degree r (g i))

include hg in
theorem substitute {f : Bits c → Bool} (hf : Degree v f) :
    Degree (v*r) (f ∘ bundle g) := by
  induction hf with
  | constant => exact .constant _ _
  | add _ _ ih jh => exact .add ih jh
  | @mul t i f _ ih =>
    rw [Nat.succ_mul,add_comm]
    exact product (hg i) ih

include hg in
theorem tree {F : Bits c → ℝ} (hF : Tree v b F) : Tree (v*r) b (F ∘ bundle g) := by
  induction hF with
  | leaf _ _ h => exact .leaf _ _ h
  | query h _ _ ih jh => exact .query (substitute hg h) ih jh
  | random μ f _ ih => exact .random μ (fun i ↦ f i ∘ bundle g) ih

end

end FormalProof4FHE.LWE.GSWOneCircular.RepeatedSwitch
