import FormalProof4FHE.LWE.GSWOneCircularTangentJoint

/-! # Doubling a shared vector one binary digit at a time -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Digit
open Recycle Restriction Extrapolate

variable {q d : ℕ} [NeZero q]

def layer (m : ℕ) (w : Vec q d) : Vec q d :=
  fun i ↦ if i.val < m then w i + w i else w i

def point (i : Fin d) (x : ZMod q) : Vec q d := fun u ↦ if u = i then x else 0

variable (F : Vec q d → ℝ) (i : Fin d)

noncomputable def branch (x : ZMod q) :=
  𝔼 w, F (layer (i.val+1) w + point i x)

theorem period (x : ZMod q) : branch F i (x+1+1) = branch F i x := by
  let E := Equiv.addRight (point i (1 : ZMod q))
  refine Fintype.expect_equiv E _ _ fun w ↦ congrArg F ?_
  funext u
  by_cases h : u = i
  · subst u
    simp [E, layer, point]
    ring
  simp [E, layer, point, h]

theorem constant (x : ZMod q) :
    branch F i x + branch F i (x+1) = branch F i 0 + branch F i 1 := by
  have h (m : ℕ) : branch F i m + branch F i (m+1) = branch F i 0 + branch F i 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, period, add_comm, ih]
  simpa using h x.val

theorem mean : (𝔼 x, branch F i x) = 𝔼 w, F (layer i.val w) := by
  unfold branch
  rw [Finset.expect_comm]
  have he (w : Vec q d) :
      (𝔼 x, F (layer (i.val+1) w + point i x)) =
        𝔼 x, F (layer i.val (w + point i x)) := by
    refine Fintype.expect_equiv (Equiv.addRight (w i)) _ _ fun x ↦ congrArg F ?_
    funext u
    by_cases h : u = i
    · subst u
      simp [layer, point]
      ring
    have hu : (u.val < i.val + 1) = (u.val < i.val) := by
      apply propext
      have := Fin.val_ne_of_ne h
      omega
    simp [layer, point, h, hu]
  simp_rw [he]
  rw [Finset.expect_comm]
  have hx (x : ZMod q) : (𝔼 w, F (layer i.val (w + point i x))) =
      𝔼 w, F (layer i.val w) :=
    Fintype.expect_equiv (Equiv.addRight (point i x)) _ _ fun _ ↦ rfl
  simp_rw [hx]
  rw [Finset.expect_const Finset.univ_nonempty]

theorem split :
    branch F i 1 - branch F i 0 =
      2 * ((𝔼 w, F (layer i.val w)) - 𝔼 w, F (layer (i.val+1) w)) := by
  have h : (𝔼 x, (branch F i x + branch F i (x+1))) = branch F i 0 + branch F i 1 := by
    simp_rw [constant]
    rw [Finset.expect_const Finset.univ_nonempty]
  have he : (𝔼 x, branch F i (x+1)) = 𝔼 x, branch F i x :=
    Fintype.expect_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  rw [Finset.expect_add_distrib, he, mean] at h
  have hz : branch F i 0 = 𝔼 w, F (layer (i.val+1) w) := by
    have hp : point i (0 : ZMod q) = 0 := by ext; simp [point]
    simp [branch, hp]
  linarith

theorem total :
    (∑ u : Fin d, (branch F u 1 - branch F u 0)) =
      2 * ((𝔼 w, F w) - 𝔼 w, F (w+w)) := by
  let f := fun m ↦ 𝔼 w, F (layer m w)
  have ht : (∑ u : Fin d, (f u.val - f (u.val+1))) = f 0 - f d := by
    rw [Finset.sum_fin_eq_sum_range, ← Finset.sum_range_sub' f d]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [dite_eq_left (Finset.mem_range.mp hj)]
  have h0 (w : Vec q d) : layer 0 w = w := by ext; simp [layer]
  have hd (w : Vec q d) : layer d w = w+w := by ext u; simp [layer, u.isLt]
  simp_rw [split, ← Finset.mul_sum]
  unfold f at ht
  rw [ht]
  simp_rw [h0, hd]

variable {m : ℕ} (a : ℕ) (e : Fin m ⊕ Fin (d-m) ≃ Fin d)
  (χ : ProbComp (ZMod q)) (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)

noncomputable def response (j : ℕ) (w : Vec q m) :=
  score (Triangle.source a χ d) (shift (a+2*j) K (pack e 0 w))

noncomputable def rate (j : ℕ) :=
  (Pr[= true | stage a e χ K 0 j]).toReal

theorem rate_eq (j : ℕ) : rate a e χ K j = 𝔼 w, response a e χ K j w := by
  unfold rate stage randomized response score
  rw [probOutput_bind_bind_swap, BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Fintype.expect_eq_sum_div_card]

theorem next_rate (j : ℕ) : rate a e χ K (j+1) = 𝔼 w, response a e χ K j (w+w) := by
  rw [rate_eq]
  refine Finset.expect_congr rfl fun w _ ↦ ?_
  have hp : pack e 0 (w+w) = pack e 0 w + pack e 0 w := by
    funext u
    obtain ⟨v,rfl⟩ := e.surjective u
    cases v <;> simp [pack, join]
  have he : a + 2*(j+1) = a+2*j+2 := by omega
  unfold response shift
  simp_rw [he, double, hp]

noncomputable def gap (k : ℕ) :=
  ∑ j ∈ Finset.range (k+1), ∑ u : Fin m,
    (branch (response a e χ K j) u 1 - branch (response a e χ K j) u 0)

theorem telescope_digits (k : ℕ) :
    gap a e χ K k = 2 * (rate a e χ K 0 - rate a e χ K (k+1)) := by
  unfold gap
  rw [← Finset.sum_range_sub' (rate a e χ K) (k+1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [total, next_rate, rate_eq]

variable [NeZero m]

def game (k : ℕ) (b : ZMod q) : ProbComp Bool := do
  let j ← $ᵗ Fin (k+1)
  let u ← $ᵗ Fin m
  let w ← $ᵗ Vec q m
  let z := layer (u.val+1) w + point u b
  Triangle.source a χ d >>= shift (a+2*j.val) K (pack e 0 z)

theorem game_eq (k : ℕ) (b : ZMod q) :
    (Pr[= true | game a e χ K k b]).toReal =
      (∑ j ∈ Finset.range (k+1), ∑ u : Fin m, branch (response a e χ K j) u b) /
        m / ((k+1 : ℕ) : ℝ) := by
  unfold game
  simp only [BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.card_fin,
    branch, response, score, Fintype.expect_eq_sum_div_card]
  rw [← Finset.sum_div, Finset.sum_fin_eq_sum_range]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [dite_eq_left (Finset.mem_range.mp hj)]

noncomputable def advantageBit (k : ℕ) :=
  (game a e χ K k 1).boolDistAdvantage (game a e χ K k 0)

theorem exact_bit (k : ℕ) :
    (m : ℝ) * advantageBit a e χ K k = 2 * step a e χ K 0 k := by
  have he : |gap a e χ K k| = 2 * (((k+1 : ℕ) : ℝ) * step a e χ K 0 k) := by
    rw [telescope_digits, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), step,
      ← Restriction.telescope]
    rfl
  rw [advantageBit, ProbComp.boolDistAdvantage, game_eq, game_eq, ← sub_div, ← sub_div,
    ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [abs_div, abs_div, abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m),
    abs_of_nonneg (Nat.cast_nonneg (k+1) : (0:ℝ) ≤ ((k+1:ℕ):ℝ)), ← gap, he]
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp

omit [NeZero m] [NeZero q] in
theorem star (u : Fin m) (w : Vec q m) (x y : Fin d) (h : x < y) :
    let z := pack e 0 (layer (u.val+1) w)
    let v := e (.inl u)
    outer a (pack e 0 (layer (u.val+1) w + point u 1)) (Triangle.rank x y h) -
      outer a (pack e 0 (layer (u.val+1) w + point u 0)) (Triangle.rank x y h) =
      (if x = v then 2^a * z y else 0) + (if y = v then 2^a * z x else 0) := by
  have hp (b : ZMod q) : pack e 0 (layer (u.val+1) w + point u b) =
      pack e 0 (layer (u.val+1) w) + point (e (.inl u)) b := by
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j <;> simp [pack, join, point]
  dsimp only
  rw [hp, hp]
  by_cases hx : x = e (.inl u)
  · have hy : y ≠ e (.inl u) := hx ▸ h.ne'
    simp [outer, Half.pair_rank, point, hx, hy]
    ring
  by_cases hy : y = e (.inl u) <;> simp [outer, Half.pair_rank, point, hx, hy]
  ring

section Family
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
variable (D : ∀ k, ViewObserver k)

local instance dim_ne (k : ℕ) : NeZero (dimension k) := ⟨by
  simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]⟩

noncomputable def cost (k : ℕ) :=
  advantageBit (cutoff k) (Slot.full k) (narrow k) (High.observer Slot.full D k) k

theorem identity (k : ℕ) :
    (dimension k : ℝ) * cost D k = 2 * scaleGap Slot.full D (fun _ ↦ 0) k :=
  exact_bit _ _ _ _ _

theorem circular_iff
    (hc : negligible (fun k ↦ ENNReal.ofReal (Joint.cost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (cost D k)) := by
  rw [Joint.circular_iff D hc]
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h h)
    intro k
    apply ENNReal.ofReal_le_ofReal
    rw [← two_mul, ← identity]
    exact le_mul_of_one_le_left (show 0 ≤ cost D k from abs_nonneg _)
      (by exact_mod_cast NeZero.pos (dimension k))
  · intro h
    let P : Polynomial ℕ := 2 * (Polynomial.X + 1)^5
    refine negligible_of_le ?_ (negligible_polynomial_mul h P)
    intro k
    have he : P.eval k = dimension k := by
      simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
        RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
    rw [he, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), identity]
    apply ENNReal.ofReal_le_ofReal
    rw [two_mul]
    exact le_add_of_nonneg_right (abs_nonneg _)

end Family
end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Digit
