import FormalProof4FHE.LWE.GSWOneCircularStoredParityBinaryPublic

/-! # Infinity-norm one SIS on the structured GSW distribution -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.SignedSIS
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters LatticeCrypto
open scoped Classical
open BinaryMatrix (Col Row table)
open BinarySystem (bit)
open Sum (inl inr)

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "C" => Col k
abbrev Index := Col k ⊕ Col k
def flag : C := inr (inl ())

abbrev Mat := Matrix (Row k ⊕ C) (Index k) R

/-- Additional rows enforce 2xᵢ − x_flag = zᵢ for short coordinates z. -/
def augment (A : Matrix (Row k) C R) : Mat k :=
  Matrix.of <| Sum.elim (fun r ↦ Sum.elim (A r) 0)
    (fun i ↦ Pi.single (inl i) 2 - Pi.single (inl (flag k)) 1 - Pi.single (inr i) 1)

def matrix (v : View k) : Mat k := augment k (table k v)

def Solves (v : View k) (y : Index k → ℤ) : Prop :=
  y ≠ 0 ∧ (∀ i, |y i| ≤ 1) ∧ matrix k v *ᵥ (fun i ↦ (y i : R)) = 0

theorem equations (v : View k) (y : Index k → ℤ) :
    matrix k v *ᵥ (fun i ↦ (y i : R)) = 0 ↔
    table k v *ᵥ (fun i ↦ (y (inl i) : R)) = 0 ∧
    ∀ i : C, ((2 * y (inl i) - y (inl (flag k)) - y (inr i) : ℤ) : R) = 0 := by
  rw [funext_iff,funext_iff (f := table k v *ᵥ _)]
  simp only [Sum.forall,mulVec,matrix,augment,of_apply,Sum.elim_inl,Sum.elim_inr,
    sub_dotProduct,single_dotProduct,one_mul,Pi.zero_apply,Int.cast_sub,Int.cast_mul,
    Int.cast_ofNat]
  simp [dotProduct,Fintype.sum_sum_type]

theorem flag_set (hk : 1 ≤ k) (v : View k) (x : C → Bool)
    (h : BinaryCompletion.Solves k v x) : x (flag k) = true := by
  apply BinarySystem.flag k hk v (x ∘ inl) (BinaryMatrix.unpackExtra k x)
  refine ⟨?_,(BinaryMatrix.product k _ _ _).mp (by rw [BinaryMatrix.reconstruct]; exact h.2)⟩
  intro he
  apply h.1
  rw [← BinaryMatrix.reconstruct k x,(Prod.mk.inj he).1,(Prod.mk.inj he).2]
  exact BinaryMatrix.reconstruct k (fun _ ↦ false)

def project (y : Index k → ℤ) (i : C) := decide (y (inl i) ≠ 0)

theorem extract (hk : 1 ≤ k) (v : View k) (y : Index k → ℤ) (h : Solves k v y) :
    BinaryCompletion.Solves k v (project k y) := by
  obtain ⟨hn,hs,he⟩ := h
  obtain ⟨ht,hz⟩ := (equations k v y).mp he
  have hq : 4 < modulus k := by
    unfold modulus scale
    exact Nat.pow_lt_pow_right (a := 2) (m := 2) (by decide) (by nlinarith)
  let a := y (inl (flag k))
  simp only [abs_le] at hs
  have ha := hs (inl (flag k))
  have eq (i : C) : 2 * y (inl i) - a - y (inr i) = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hz i))
    have := hs (inl i)
    have := hs (inr i)
    rw [Int.natAbs_natCast]
    omega
  have an : a ≠ 0 := by
    intro h0
    apply hn
    funext j
    rcases j with i | i <;> have := eq i <;> have := hs (inr i) <;> simp only [Pi.zero_apply] <;> omega
  refine ⟨fun h0 ↦ an (by simpa [project,a] using congrFun h0 (flag k)),?_⟩
  have aux (i : C) : y (inl i) = a * (if project k y i then 1 else 0) := by
    have := eq i
    have := hs (inr i)
    simp only [project,decide_eq_true_eq]
    split <;> simp <;> omega
  rcases (show a = 1 ∨ a = -1 by omega) with hp | hp
  · convert ht using 2
    funext i
    simp [Function.comp,bit,aux i,hp]
  · have he : (fun i : C ↦ (y (inl i) : R)) = -(bit k ∘ project k y) := by
      funext i
      simp [Function.comp,bit,aux i,hp]
      split <;> simp
    rwa [he,mulVec_neg,neg_eq_zero] at ht

def extend (x : C → Bool) : Index k → ℤ :=
  Sum.elim (fun i ↦ if x i then 1 else 0) (fun i ↦ if x i then 1 else -1)

theorem embed (hk : 1 ≤ k) (v : View k) (x : C → Bool)
    (h : BinaryCompletion.Solves k v x) : Solves k v (extend k x) := by
  have hf := flag_set k hk v x h
  refine ⟨fun he ↦ ?_,?_,(equations k v _).mpr ⟨?_,?_⟩⟩
  · simpa [extend,hf] using congrFun he (inl (flag k))
  · rintro (i|i) <;> cases hx : x i <;> norm_num [extend,hx]
  · convert h.2 using 2
    funext i
    simp [extend,bit]
  intro i
  cases hx : x i <;> norm_num [extend,hx,hf]

open Digits.Relation (instanceView)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
abbrev Solver := View k → Index k → ℤ

noncomputable def hit (g : Solver k) (v : View k) : ℝ := if Solves k v (g v) then 1 else 0

noncomputable def success (g : Solver k) :=
  Fibers.conditioned k (fun s B ↦ Conditional.mean k (fun x ↦ hit k g (instanceView k s B x)))

theorem forward (hk : 1 ≤ k) (g : Solver k) :
    success k g ≤ BinarySearch.success k (project k ∘ g) := by
  refine Finset.expect_le_expect fun B _ ↦ Finset.expect_le_expect fun s _ ↦
    Trace.mono k fun x ↦ ?_
  simp only [hit,BinarySearch.hit,Function.comp_apply]
  split
  next h => rw [ite_eq_left (extract k hk _ _ h)]
  split <;> norm_num

theorem backward (hk : 1 ≤ k) (g : BinarySearch.Solver k) :
    BinarySearch.success k g ≤ success k (extend k ∘ g) := by
  refine Finset.expect_le_expect fun B _ ↦ Finset.expect_le_expect fun s _ ↦
    Trace.mono k fun x ↦ ?_
  simp only [hit,BinarySearch.hit,Function.comp_apply]
  split
  next h => rw [ite_eq_left (embed k hk _ _ h)]
  split <;> norm_num

local notation "S" => Circuit.wires k

/-- Each signed coordinate has a magnitude bit and a sign bit. -/
def SmallSolver (b : ℕ) (g : Solver k) : Prop :=
  (∀ v i, |g v i| ≤ 1) ∧
  ∀ i, Builds S {fun v ↦ decide (g v i ≠ 0)} b ∧ Builds S {fun v ↦ decide (g v i < 0)} b

theorem compile {b : ℕ} (g : BinarySearch.Solver k)
    (hg : ∀ i, Builds S {fun v ↦ g v i} b) : SmallSolver k (b+1) (extend k ∘ g) := by
  constructor
  · intro v i
    rcases i with i | i <;> cases hx : g v i <;> norm_num [extend,hx]
  rintro (i|i)
  · have e (v : View k) : decide (extend k (g v) (inl i) ≠ 0) = g v i := by
      cases hx : g v i <;> simp [extend,hx]
    have z (v : View k) : decide (extend k (g v) (inl i) < 0) = false := by
      cases hx : g v i <;> simp [extend,hx]
    simp only [Function.comp_apply,e,z]
    exact ⟨(hg i).budget (by omega),(.constant _ _ : Builds S _ 0).budget (by omega)⟩
  have e (v : View k) : decide (extend k (g v) (inr i) ≠ 0) = true := by
    cases hx : g v i <;> simp [extend,hx]
  have z (v : View k) : decide (extend k (g v) (inr i) < 0) = !(g v i) := by
    cases hx : g v i <;> simp [extend,hx]
  simp only [Function.comp_apply,e,z]
  exact ⟨(.constant _ _ : Builds S _ 0).budget (by omega),
    (combine (hg i) (.constant _ false) fun a _ ↦ !a).budget (by omega)⟩

def Secure : Prop :=
  ∀ (B : Polynomial ℕ) (g : ∀ j, Solver j), (∀ j, SmallSolver j (B.eval j) (g j)) →
    negligible (fun j ↦ ENNReal.ofReal (success j (g j)))

theorem binary_iff : BinarySearch.Secure ↔ Secure := by
  constructor
  · intro h B g hg
    refine negligible_of_eventuallyLE ?_ (h B (fun j ↦ project j ∘ g j)
      (fun j i ↦ ((hg j).2 (inl i)).1))
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    exact ENNReal.ofReal_le_ofReal (forward j hj _)
  intro h B g hg
  refine negligible_of_eventuallyLE ?_ (h (B+1) (fun j ↦ extend j ∘ g j)
    (fun j ↦ by rw [Polynomial.eval_add,Polynomial.eval_one]; exact compile j _ (hg j)))
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  exact ENNReal.ofReal_le_ofReal (backward j hj _)

theorem oneWay_iff : OneWay ↔ Secure := BinarySearch.oneWay_iff.trans binary_iff

theorem circular_iff (hl : Hard dimension) : Circular ↔ Secure :=
  (circular_iff_oneWay hl).trans oneWay_iff

theorem failure_iff (hl : Hard dimension) :
    ¬ Circular ↔ ∃ (B : Polynomial ℕ) (g : ∀ j, Solver j),
      (∀ j, SmallSolver j (B.eval j) (g j)) ∧
      ¬ negligible (fun j ↦ ENNReal.ofReal (success j (g j))) := by
  rw [circular_iff hl]
  unfold Secure
  simp only [not_forall,exists_prop]

local notation "W" => width k

def inputs : Signals (Mat k) := Set.range fun a : (Row k ⊕ C) × Index k × Fin W ↦
  fun A ↦ (word W (A a.1 a.2.1)).getLsbD a.2.2.val

theorem wiring : Builds (BinaryPublic.inputs k) (pull (augment k) (inputs k)) 0 := by
  unfold inputs pull
  rw [← Set.range_comp]
  have entry (a : (Row k ⊕ C) × Index k × Fin W) :
      Builds (BinaryPublic.inputs k)
        {fun A ↦ (word W (augment k A a.1 a.2.1)).getLsbD a.2.2.val} 0 := by
    rcases a with ⟨r|i,c,u⟩
    · cases c with
      | inl j => exact single ⟨(r,j,u),rfl⟩
      | inr j =>
        simp only [augment,of_apply,Sum.elim_inl,Sum.elim_inr]
        exact .constant _ _
    simp only [augment,of_apply,Sum.elim_inr]
    exact .constant _ _
  simpa only [mul_zero] using! bank _ entry

/-- Hardness when every input wire reads a bit of the augmented matrix. -/
theorem matrix_only (hl : Hard dimension) (P : Polynomial ℕ)
    (G : ∀ j, Mat j → Index j → ℤ)
    (hg : ∀ j i, Builds (inputs j) {fun A ↦ decide (G j A i ≠ 0)} (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (success j (G j ∘ matrix j))) := by
  have h := BinaryPublic.secure hl P (fun j ↦ project j ∘ G j ∘ augment j) (by
    intro j i
    have hu := (hg j (inl i)).subst (augment j)
    rw [show pull (augment j) {fun A ↦ decide (G j A (inl i) ≠ 0)} =
      {(fun A ↦ decide (G j A (inl i) ≠ 0)) ∘ augment j} from Set.image_singleton] at hu
    simpa only [zero_add] using! Builds.series (wiring j) hu)
  refine negligible_of_eventuallyLE ?_ h
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  exact ENNReal.ofReal_le_ofReal (forward j hj (G j ∘ matrix j))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.SignedSIS
