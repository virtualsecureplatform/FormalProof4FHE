import FormalProof4FHE.LWE.GSWOneCircularHalf

/-! # Restoring specified rows of the independently randomized triangle -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Half
open Recycle Restriction

variable {q d : ℕ} [NeZero q]
local notation "Rows" => Finset (Triangle.Index d)
local notation "Flags" => (Triangle.Index d → Bool)
local notation "V" => Vec q (d.choose 2)
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)

def flags (S T : Rows) (w : Flags) : Flags :=
  fun i ↦ if i ∈ S then false else if i ∈ T then true else w i

noncomputable def mean (f : Flags → ℝ) (S T : Rows) :=
  𝔼 w : Flags, f (flags S T w)

def toggle (i : Triangle.Index d) : Equiv.Perm Flags where
  toFun w j := if j = i then !w j else w j
  invFun w j := if j = i then !w j else w j
  left_inv w := by funext j; by_cases h : j = i <;> simp [h]
  right_inv w := by funext j; by_cases h : j = i <;> simp [h]

theorem restore (f : Flags → ℝ) (S T : Rows) (i : Triangle.Index d)
    (hs : i ∉ S) (ht : i ∉ T) :
    mean f (insert i S) T = 2 * mean f S T - mean f S (insert i T) := by
  have eq : mean f S T = 𝔼 w : Flags, f (flags S T (toggle i w)) :=
    Fintype.expect_equiv (toggle i).symm _ _ (by intro w; simp)
  rw [eq_sub_iff_add_eq, two_mul, eq]
  conv_rhs => lhs; rw [← eq]
  unfold mean
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun w _ ↦ ?_
  cases hw : w i
  · congr 2 <;> funext j <;> by_cases hj : j = i <;> simp [flags, toggle, hj, hs, ht, hw]
  · rw [add_comm]
    congr 2 <;> funext j <;> by_cases hj : j = i <;> simp [flags, toggle, hj, hs, ht, hw]

theorem restore_bound (f : Flags → ℝ) (S : Rows) (ε : ℝ)
    (hb : ∀ T ⊆ S, |mean f ∅ T| ≤ ε) :
    |mean f S ∅| ≤ 3^S.card * ε := by
  suffices ∀ R T : Rows, R ⊆ S → T ⊆ S → Disjoint R T →
      |mean f R T| ≤ 3^R.card * ε from this S ∅ le_rfl (Finset.empty_subset _) (by simp)
  intro R
  induction R using Finset.induction_on with
  | empty => intro T _ ht _; simpa using hb T ht
  | @insert i R hi ih =>
    intro T hr ht hd
    rw [Finset.insert_subset_iff] at hr
    rw [Finset.disjoint_insert_left] at hd
    rw [restore f R T i hi hd.1, Finset.card_insert_of_notMem hi, pow_succ]
    have h₁ := ih T hr.2 ht hd.2
    have h₂ := ih (insert i T) hr.2 (Finset.insert_subset hr.1 ht)
      (Finset.disjoint_insert_right.mpr ⟨hi,hd.2⟩)
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith

def marked (T : Rows) : Flags := fun i ↦ decide (i ∈ T)

def combine (w : Flags) (T : Rows) : Equiv.Perm (V × V) where
  toFun x := (fun i ↦ if i ∈ T then (if w i then x.1 i + x.2 i else x.2 i) else x.1 i,
    fun i ↦ if i ∈ T ∧ w i = false then x.1 i else x.2 i)
  invFun x := (fun i ↦ if i ∈ T then (if w i then x.1 i - x.2 i else x.2 i) else x.1 i,
    fun i ↦ if i ∈ T ∧ w i = false then x.1 i else x.2 i)
  left_inv x := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ T <;> cases hw : w i <;> simp [hi,hw]
  right_inv x := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ T <;> cases hw : w i <;> simp [hi,hw]

variable (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)

omit [NeZero q] in
theorem noise_add (w : Flags) (T : Rows) (z v : V) :
    noise a w z + noise a (marked T) v =
      noise a (flags ∅ T w) (combine w T (z,v)).1 := by
  funext i
  by_cases hi : i ∈ T <;> cases hw : w i <;> simp [noise, marked, flags, combine, hi, hw, mul_add]

def fixed (w : Flags) (X : Raw) : ProbComp Bool := do
  let z ← $ᵗ V
  K (X.1, X.2 + noise a w z)

theorem combined (T : Rows) (w : Flags) (X : Raw) :
    evalDist (fixed a (fixed a K (marked T)) w X) =
      evalDist (fixed a K (flags ∅ T w) X) := by
  unfold fixed
  let L := fun x : V × V ↦ K (X.1, X.2 + noise a (flags ∅ T w) x.1)
  have h := (split_draw (combine (q := q) w T) L).trans
    (split_draw (Equiv.refl _) L).symm
  simp only [L, Equiv.refl_apply, ← noise_add, ← add_assoc] at h
  refine h.trans ?_
  exact evalDist_bind_congr' _ fun z ↦
    SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

noncomputable def signed (w : Flags) :=
  (Pr[= true | Triangle.source a χ d >>= fixed a K w]).toReal -
    (Pr[= true | ($ᵗ Raw) >>= K]).toReal

theorem uniform_fixed (w : Flags) :
    evalDist (($ᵗ Raw) >>= fixed a K w) = evalDist (($ᵗ Raw) >>= K) := by
  unfold fixed
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ V) (by simp)]
  refine evalDist_bind_congr' _ fun z ↦ ?_
  let E := Equiv.addRight ((0, noise a w z) : Raw)
  have h (X : Raw) : E X = (X.1, X.2 + noise a w z) := by simp [E, Prod.ext_iff]
  simpa only [h] using evalDist_bind_bijective_uniform_cross E E.bijective K

theorem marked_cost (T : Rows) :
    |mean (signed a χ K) ∅ T| =
      LearningWithErrors.realAdvantage (binary d (d.choose 2) χ)
        (test a (fixed a K (marked T))) := by
  have h : evalDist (Triangle.source a χ d >>= blur a (fixed a K (marked T))) =
      evalDist (($ᵗ Flags) >>= fun w ↦ Triangle.source a χ d >>= fixed a K (flags ∅ T w)) := by
    unfold blur
    rw [evalDist_bind_bind_swap]
    exact evalDist_bind_congr' _ fun w ↦ evalDist_bind_congr' _ fun X ↦ combined a K T w X
  rw [← cost_eq]
  unfold ProbComp.boolDistAdvantage mean signed
  rw [probOutput_congr rfl h, probOutput_congr rfl (uniform_fixed a K (marked T)),
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, Finset.expect_sub_distrib,
    Fintype.expect_const, Fintype.expect_eq_sum_div_card]

noncomputable def restoredGap (S : Rows) :=
  (Triangle.source a χ d >>= K).boolDistAdvantage
    (($ᵗ Flags) >>= fun w ↦ Triangle.source a χ d >>= fixed a K (flags S ∅ w))

theorem restored_comparison (S : Rows) (ε : ℝ)
    (hb : ∀ T ⊆ S, LearningWithErrors.realAdvantage (binary d (d.choose 2) χ)
        (test a (fixed a K (marked T))) ≤ ε) :
    |(Triangle.source a χ d >>= K).boolDistAdvantage (($ᵗ Raw) >>= K) -
      restoredGap a χ K S| ≤ 3^S.card * ε := by
  refine le_trans ?_ (restore_bound (signed a χ K) S ε (fun T ht ↦
    (marked_cost a χ K T).le.trans (hb T ht)))
  unfold restoredGap ProbComp.boolDistAdvantage mean signed
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, Finset.expect_sub_distrib,
    Fintype.expect_const, Fintype.expect_eq_sum_div_card]
  exact (abs_abs_sub_abs_le _ _).trans (by rw [sub_sub_sub_cancel_left])

section Family

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {r : ℕ → ℕ}
  (e : ∀ k, Fin (r k) ⊕ Fin (dimension k - r k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k)
  (S : ∀ k, Finset (Triangle.Index (r k)))

noncomputable def residual (k : ℕ) :=
  restoredGap (cutoff k) (narrow k) (High.observer e D k) (S k)

theorem circular_iff_restored
    (lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ r k) (hi : ∀ k, r k ≤ dimension k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (P : Polynomial ℕ) (hp : ∀ᶠ k in Filter.atTop, 3^(S k).card ≤ P.eval k)
    (ε : ℕ → ℝ) (he : negligible (fun k ↦ ENNReal.ofReal (ε k)))
    (hb : ∀ k, ∀ T ⊆ S k, LearningWithErrors.realAdvantage
      (binary (r k) ((r k).choose 2) (narrow k))
      (test (cutoff k) (fixed (cutoff k) (High.observer e D k) (marked T))) ≤ ε k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (residual e D S k)) := by
  rw [Core.circular_iff_block e D lo hi hz]
  have h : negligible (fun k ↦ ENNReal.ofReal |Core.tableGap e D k - residual e D S k|) := by
    refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul he P)
    filter_upwards [hp] with k hk
    refine (ENNReal.ofReal_le_ofReal (restored_comparison (cutoff k) (narrow k)
      (High.observer e D k) (S k) (ε k) (hb k))).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ← Nat.cast_ofNat (n := 3) (R := ℝ),
      ← Nat.cast_pow, ENNReal.ofReal_natCast]
    exact mul_le_mul_left (Nat.cast_le.mpr hk) _
  constructor
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by
      linarith [neg_le_abs (Core.tableGap e D k - residual e D S k)])
  · intro hr
    refine negligible_of_le ?_ (negligible_ofReal_add hr h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by
      linarith [le_abs_self (Core.tableGap e D k - residual e D S k)])

end Family

end FormalProof4FHE.LWE.GSWOneCircular.Half
