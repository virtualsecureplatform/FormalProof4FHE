import FormalProof4FHE.LWE.GSWOneCircularVoteCurveRate

/-! # Amplifying concentrated scores on one input with randomized circuits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VoteCurve

/-! ## Implementing the centered majority reader -/

section

open OracleComp
open scoped FormalProof4FHE ENNReal
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed (total expand)
open TriangleCenter (yes complement)
open OrderRank (chooseTest choose_size)

/-- A fair choice between two experiments. -/
def toss (P Q : ProbComp Bool) : ProbComp Bool :=
  ($ᵗ Bool) >>= fun b ↦ if b then P else Q

def three (a b c : Bool) := (a && b) || ((a || b) && c)

def trial (P : ProbComp Bool) : ProbComp Bool := do
  let x ← P
  let y ← P
  let z ← P
  pure (three x y z)

/-- Resample only the coins. A single input is used for all trials. -/
def ballot (C : ProbComp Bool) : ℕ → ProbComp Bool → ProbComp Bool
  | 0, P => toss P (Bool.not <$> C)
  | n+1, P => trial (ballot C n P)

theorem bool_bind (P : ProbComp Bool) (K : Bool → ProbComp Bool) :
    yes (P >>= K) = yes P * yes (K true) + (1 - yes P) * yes (K false) := by
  have h := total P
  rw [Fintype.sum_bool] at h
  change Extrapolate.score P K = _
  rw [expand, Fintype.sum_bool]
  unfold yes Sketch.accept
  rw [show Pr[= false | P].toReal = 1 - Pr[= true | P].toReal by linarith]

theorem toss_eq (P Q : ProbComp Bool) : yes (toss P Q) = (yes P + yes Q) / 2 := by
  have ht : yes ($ᵗ Bool) = 1/2 := by norm_num [yes,probOutput_uniformSample]
  unfold toss
  rw [bool_bind,ht]
  simp only [↓reduceIte,Bool.false_eq_true]
  ring

theorem trial_eq (P : ProbComp Bool) : yes (trial P) = 3*(yes P)^2 - 2*(yes P)^3 := by
  have hp : yes (pure true) = 1 := by simp [yes]
  have hn : yes (pure false) = 0 := by simp [yes]
  simp only [trial, bool_bind, three, Bool.true_or, Bool.false_or,
    Bool.true_and, Bool.false_and, hp, hn]
  ring

theorem ballot_eq (C : ProbComp Bool) (n : ℕ) (P : ProbComp Bool) :
    yes (ballot C n P) = curve n (yes C) (yes P) := by
  induction n with
  | zero => rw [ballot,toss_eq,complement,curve,boosts]; ring
  | succ n ih => rw [ballot,trial_eq,ih,vote]

variable {X : Type} {S : Signals X} {D : X → ProbComp Bool} {b : ℕ}

theorem constant (S : Signals X) (C : ProbComp Bool) (b : ℕ) :
    Mixture S (fun _ ↦ C) b := by
  have h := of_coins (S := S) C (fun u _ ↦ u) (b := b)
    (fun u ↦ (Builds.constant S u).budget (Nat.zero_le b))
  simpa only [bind_pure] using h

theorem initial (h : Mixture S D b) (C : ProbComp Bool) :
    Mixture S (fun x ↦ ballot C 0 (D x)) b := by
  apply choose_size ($ᵗ Bool)
    (fun c x ↦ if c then D x else Bool.not <$> C)
  intro c
  cases c
  · exact constant _ _ _
  · exact h

theorem point (a b c : Bool) :
    Sketch.accept (pure (three a b c)) =
      Sketch.accept (pure a) * Sketch.accept (pure b) +
      Sketch.accept (pure a) * Sketch.accept (pure c) +
      Sketch.accept (pure b) * Sketch.accept (pure c) -
      2 * Sketch.accept (pure a) * Sketch.accept (pure b) * Sketch.accept (pure c) := by
  cases a <;> cases b <;> cases c <;> norm_num [Sketch.accept,three]

theorem trial_size (h : Mixture S D b) :
    Mixture S (fun x ↦ trial (D x)) (5*b + 4) := by
  obtain ⟨I,inst,p,f,hp,ht,hf,he⟩ := h
  refine ⟨I × I × I,inferInstance, fun i ↦ p i.1 * (p i.2.1 * p i.2.2),
    fun i x ↦ three (f i.1 x) (f i.2.1 x) (f i.2.2 x),
    fun _ ↦ mul_nonneg (hp _) (mul_nonneg (hp _) (hp _)),?_,?_,?_⟩
  · simp only [Fintype.sum_prod_type,← Finset.mul_sum,ht,mul_one]
  · intro i
    exact (combine (combine (hf i.1) (hf i.2.1) (· && ·))
      (combine (combine (hf i.1) (hf i.2.1) (· || ·)) (hf i.2.2) (· && ·))
      (· || ·)).budget (by omega)
  · intro x
    change yes (trial (D x)) = _
    rw [trial_eq]
    change 3 * Sketch.accept (D x)^2 - 2 * Sketch.accept (D x)^3 = _
    rw [he]
    have hw (p q r : ℝ) (a b c : Bool) :
        p * (q*r) * Sketch.accept (pure (three a b c)) =
          p * Sketch.accept (pure a) * (q * Sketch.accept (pure b)) * r +
          p * Sketch.accept (pure a) * q * (r * Sketch.accept (pure c)) +
          p * (q * Sketch.accept (pure b)) * (r * Sketch.accept (pure c)) -
          2 * (p * Sketch.accept (pure a) * (q * Sketch.accept (pure b)) *
            (r * Sketch.accept (pure c))) := by rw [point]; ring
    simp only [Fintype.sum_prod_type,hw,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,ht,mul_one,one_mul]
    ring

theorem cost_aux (h : Mixture S D b) (C : ProbComp Bool) (n : ℕ) :
    Mixture S (fun x ↦ ballot C n (D x)) (5^n*(b+1)-1) := by
  induction n with
  | zero => simpa using initial h C
  | succ n ih =>
    apply TableMoment.grow (trial_size ih)
    rw [pow_succ',mul_assoc]
    have : 0 < 5^n*(b+1) := by positivity
    omega

theorem cost (h : Mixture S D b) (C : ProbComp Bool) (n : ℕ) :
    Mixture S (fun x ↦ ballot C n (D x)) (5^n*(b+1)) :=
  TableMoment.grow (cost_aux h C n) (Nat.sub_le _ _)

end

/-! ## Taking means after reusing a single table -/

section

open OracleComp
open scoped FormalProof4FHE ENNReal
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed (total expand)
open TriangleCenter (yes complement)
open OrderRank (chooseTest choose_size)

open BoundedMoment Extrapolate

theorem unit (P : ProbComp Bool) : yes P ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  simpa only [yes, ENNReal.toReal_one] using
    (ENNReal.toReal_mono (by simp) (probOutput_le_one (mx := P) (x := true)))

variable {X : Type} [Fintype X]

theorem transport (R : ProbComp X) (D : X → ProbComp Bool) (C P : ProbComp Bool) (n : ℕ)
    {ε : ℝ} (h : (expectation R fun x ↦ |yes (D x) - yes P|) ≤ ε) :
    |score R (fun x ↦ ballot C n (D x)) - curve n (yes C) (yes P)| ≤ 2^n * ε := by
  change |Pr[= true | R >>= fun x ↦ ballot C n (D x)].toReal - _| ≤ _
  rw [PartialSearch.event]
  change |(expectation R fun x ↦ yes (ballot C n (D x))) - _| ≤ _
  simp only [ballot_eq]
  have ht := NativeAux.abs_average R (fun x ↦ curve n (yes C) (yes (D x)))
    (fun _ ↦ curve n (yes C) (yes P))
  rw [expectation_const] at ht
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^n)))
  unfold expectation
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [mul_left_comm (2^n : ℝ)]
  exact mul_le_mul_of_nonneg_left (lip (unit C) (unit (D x)) (unit P) n) ENNReal.toReal_nonneg

theorem compare (R U : ProbComp X) (D : X → ProbComp Bool) (P Q : ProbComp Bool) (n : ℕ)
    {ε : ℝ} (hr : (expectation R fun x ↦ |yes (D x) - yes P|) ≤ ε)
    (hu : (expectation U fun x ↦ |yes (D x) - yes Q|) ≤ ε) :
    let A := fun x ↦ ballot (toss P Q) n (D x)
    |(|score R A - score U A|) - boosts n (|yes P - yes Q|/2)| ≤ 2 * 2^n * ε := by
  intro A
  have hx := transport R D (toss P Q) P n hr
  have hy := transport U D (toss P Q) Q n hu
  rw [toss_eq] at hx hy
  rw [← separation (unit P) (unit Q)]
  apply le_trans (abs_abs_sub_abs_le _ _)
  change |score R A - score U A - _| ≤ _
  dsimp [A]
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

end

end FormalProof4FHE.LWE.GSWOneCircular.VoteCurve
