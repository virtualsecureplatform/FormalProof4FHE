import FormalProof4FHE.LWE.GSWOneCircularColor

/-! # A single binary LWE test for all interactions using at most half the colors -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Color
open Interaction Extrapolate

section Draw

variable {α β : Type} [Fintype β] [SampleableType β]

def mix (T : β → α → ProbComp Bool) (x : α) := ($ᵗ β) >>= fun b ↦ T b x

theorem mix_delta (S U : ProbComp α) (T : β → α → ProbComp Bool) :
    delta S U (mix T) = 𝔼 b, delta S U (T b) := by
  unfold delta score mix
  rw [probOutput_bind_bind_swap S, probOutput_bind_bind_swap U,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.expect_eq_sum_div_card,
    Finset.sum_sub_distrib, sub_div]

variable {r : ℕ}

def labels : (Palette r → Bool) ≃ Labels r where
  toFun b := Finset.univ.filter fun i ↦ b i = true
  invFun V i := decide (i ∈ V)
  left_inv b := by funext i; simp
  right_inv V := by ext; simp

def drawSet (T : Labels r → α → ProbComp Bool) := mix fun b ↦ T (labels b)

theorem set_delta (S U : ProbComp α) (T : Labels r → α → ProbComp Bool) :
    delta S U (drawSet T) = (∑ V, delta S U (T V)) / (4:ℝ)^r := by
  unfold drawSet
  rw [mix_delta, Fintype.expect_eq_sum_div_card,
    Equiv.sum_comp labels (fun V ↦ delta S U (T V))]
  simp only [Fintype.card_fun, Palette, Fintype.card_bool, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Nat.mul_comm 2 r, pow_mul]
  rw [← pow_mul, Nat.mul_comm r 2, pow_mul]
  norm_num

end Draw

variable {q d r : ℕ} [NeZero q] [NeZero r] (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)

local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "RealInput" => LearningWithErrors.distr (binary d (d.choose 2) χ)
local notation "NullInput" => LearningWithErrors.uniformDistr (binary d (d.choose 2) χ)

noncomputable def value (S : Groups N) :=
  Half.signed a χ K (fun i ↦ decide (i ∉ S))

def force (T : Groups N) := Half.test a (Half.fixed a K (Half.marked T))

theorem force_delta (T : Groups N) :
    delta RealInput NullInput (force a K T) =
      𝔼 w : Fin N → Bool, value a χ K (Finset.univ.filter fun i ↦ w i = false ∧ i ∉ T) := by
  have h : evalDist (Triangle.source a χ d >>= Half.blur a (Half.fixed a K (Half.marked T))) =
      evalDist (($ᵗ (Fin N → Bool)) >>= fun w ↦
        Triangle.source a χ d >>= Half.fixed a K (Half.flags ∅ T w)) := by
    unfold Half.blur
    rw [evalDist_bind_bind_swap]
    exact evalDist_bind_congr' _ fun w ↦ evalDist_bind_congr' _ fun X ↦ Half.combined a K T w X
  have he (w : Fin N → Bool) : value a χ K (Finset.univ.filter fun i ↦ w i = false ∧ i ∉ T) =
      Half.signed a χ K (Half.flags ∅ T w) := by
    unfold value
    congr 1
    funext i
    by_cases hi : i ∈ T <;> cases hw : w i <;> simp [Half.flags, hi, hw]
  unfold delta score force
  have hr := Half.real_law a χ (Half.fixed a K (Half.marked T))
  have hu := Half.uniform_law a χ (Half.fixed a K (Half.marked T))
  unfold LearningWithErrors.realExperiment at hr
  unfold LearningWithErrors.randomExperiment at hu
  rw [probOutput_congr rfl hr, probOutput_congr rfl hu,
    probOutput_congr rfl h, probOutput_congr rfl (Half.uniform_fixed a K (Half.marked T))]
  simp_rw [he]
  unfold Half.signed
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal, Finset.expect_sub_distrib,
    Fintype.expect_const, Fintype.expect_eq_sum_div_card]

def atSet (U : Labels r) :=
  mix fun t : Fin N → Fin r ↦ force a K (Finset.univ.filter fun i ↦ t i ∉ first r U.card)

theorem atSet_delta (U : Labels r) (hu : U.card ≤ r) :
    delta RealInput NullInput (atSet a K U) = Color.response (value a χ K) U := by
  rw [average _ U hu, atSet, mix_delta]
  refine Finset.expect_congr rfl fun t _ ↦ ?_
  rw [force_delta]
  simp

def term (V W : Labels r) : Raw → ProbComp Bool :=
  if W ⊆ V then Extrapolate.signed W.card (atSet a K (V \ W)) (fun _ ↦ pure false)
  else fun _ ↦ pure false

def group (V : Labels r) : Raw → ProbComp Bool :=
  if V.card ≤ r then drawSet (term a K V) else fun _ ↦ pure false

def test (r : ℕ) [NeZero r] := drawSet (group (r := r) a K)

theorem group_delta (V : Labels r) :
    delta RealInput NullInput (group a K V) =
      (if V.card ≤ r then mass (value a χ K) V else 0) / 2 / 4^r := by
  have hz : delta RealInput NullInput (fun _ ↦ pure false) = 0 := by simp [delta, score]
  by_cases hv : V.card ≤ r
  · rw [group, ite_eq_left hv, ite_eq_left hv, set_delta, inversion]
    conv_rhs => lhs; rw [Finset.sum_div]
    have he : V.powerset = Finset.univ.filter (fun W ↦ W ⊆ V) := by ext; simp
    rw [he, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    by_cases hw : W ⊆ V
    · rw [term, ite_eq_left hw, ite_eq_left hw, delta_signed, hz, sub_zero,
        atSet_delta a χ K _ ((Finset.card_le_card Finset.sdiff_subset).trans hv)]
    · simp [term, hw, hz]
  · simp [group, hv, hz]

theorem identity (r : ℕ) [NeZero r] :
    value a χ K Finset.univ - tail (value a χ K) r =
      (2 * 16^r) * delta RealInput NullInput (test a K r) := by
  have hf : value a χ K Finset.univ = response (value a χ K) (Finset.univ : Labels r) := by
    simp [response, retain]
  rw [hf, decompose, Finset.powerset_univ, tail,
    ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun V : Labels r ↦ r < V.card) (f := mass (value a χ K)), add_sub_cancel_left,
    test, set_delta]
  simp_rw [group_delta]
  rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_filter]
  simp only [not_lt]
  rw [show (16:ℝ) = 4 * 4 by norm_num, mul_pow]
  field_simp

theorem clean :
    |value a χ K Finset.univ| =
      (Triangle.source a χ d >>= K).boolDistAdvantage (($ᵗ Raw) >>= K) := by
  have h : evalDist (Triangle.source a χ d >>= Half.fixed a K (fun _ ↦ false)) =
      evalDist (Triangle.source a χ d >>= K) := by
    refine evalDist_bind_congr' _ fun X ↦ ?_
    have hz (z : Recycle.Vec q N) : Half.noise a (fun _ ↦ false) z = 0 := by
      funext i; simp [Half.noise]
    simp only [Half.fixed, hz, add_zero, Prod.mk.eta]
    exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _
  unfold value Half.signed ProbComp.boolDistAdvantage
  simp only [Finset.mem_univ, not_true_eq_false, decide_false]
  rw [probOutput_congr rfl h]

theorem comparison (r : ℕ) [NeZero r] :
    |(Triangle.source a χ d >>= K).boolDistAdvantage (($ᵗ Raw) >>= K) -
      abs (tail (value a χ K) r)| ≤
      (2 * 16^r) * LearningWithErrors.realAdvantage (binary d N χ) (test a K r) := by
  rw [← clean, advantage_eq_boolDistAdvantage]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [identity, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * 16^r)]
  exact le_rfl

end FormalProof4FHE.LWE.GSWOneCircular.Color
