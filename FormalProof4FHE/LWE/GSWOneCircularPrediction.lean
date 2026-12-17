import FormalProof4FHE.LWE.GSWOneCircularHybridFamily
import FormalProof4FHE.Probability.BinaryGuessCheck

/-! # Replacing complete controls by independent messages

For a single index, the two candidate views use the same private coins.
The tester receives these views alone. The gap across that step equals
its signed prediction bias for the omitted bit. -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Prediction
open BinaryGuessCheck

abbrev Bits (n : ℕ) := Fin n → Bool

variable {n : ℕ} {α V : Type} (draw : ProbComp α) (key : α → Bits n)
  (view : α → Bits n → V) (D : V → ProbComp Bool)

def mix (j : ℕ) (s r : Bits n) : Bits n := fun t ↦ if t.val < j then r t else s t

def stage (j : ℕ) : ProbComp Bool := do
  let x ← draw
  let r ← $ᵗ Bits n
  D (view x (mix j (key x) r))

def offer (i : Fin n) (x : α) (r : Bits n) (b : Bool) :=
  view x (Function.update (mix i.val (key x) r) i b)

def source (i : Fin n) : ProbComp (Bool × (Bool → V)) := do
  let x ← draw
  let r ← $ᵗ Bits n
  return (key x i, offer key view i x r)

def check (b : Bool) (v : Bool → V) := D (v b)

def choice (i : Fin n) (same : Bool) : ProbComp Bool := do
  let x ← draw
  let r ← $ᵗ Bits n
  D (offer key view i x r (if same then key x i else !(key x i)))

theorem actual (i : Fin n) :
    choice draw key view D i true = stage draw key view D i.val := by
  have h (x : α) (r : Bits n) : Function.update (mix i.val (key x) r) i (key x i) =
      mix i.val (key x) r := by
    funext t
    by_cases ht : t = i
    · subst t; simp [mix]
    · rw [Function.update_of_ne ht]
  simp only [choice, stage, offer, ite_true, h]

def toggle (i : Fin n) : Equiv.Perm (Bits n) where
  toFun r t := if t = i then !(r t) else r t
  invFun r t := if t = i then !(r t) else r t
  left_inv r := by funext t; by_cases h : t = i <;> simp [h]
  right_inv r := by funext t; by_cases h : t = i <;> simp [h]

theorem next (i : Fin n) :
    evalDist (($ᵗ Bool) >>= choice draw key view D i) =
      evalDist (stage draw key view D (i.val+1)) := by
  unfold choice stage
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun x ↦ ?_
  rw [evalDist_bind_bind_swap]
  let K := fun r ↦ D (view x (mix (i.val+1) (key x) r))
  have hr : evalDist (($ᵗ Bits n) >>= fun r ↦ ($ᵗ Bool) >>= fun b ↦
      K (if b then r else toggle i r)) = evalDist (($ᵗ Bits n) >>= K) := by
    rw [evalDist_bind_bind_swap]
    conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      ($ᵗ Bool) (by simp)]
    refine evalDist_bind_congr' _ fun b ↦ ?_
    cases b
    · exact evalDist_bind_bijective_uniform_cross (toggle i) (toggle i).bijective K
    · rfl
  refine Eq.trans ?_ hr
  refine evalDist_bind_congr' _ fun r ↦ ?_
  have h (b : Bool) : K (if b then r else toggle i r) =
      D (offer key view i x r (if b then r i else !(r i))) := by
    unfold K offer
    congr 2
    funext t
    by_cases ht : t = i
    · subst t; cases b <;> simp [mix, toggle]
    · rw [Function.update_of_ne ht]
      have he : t.val < i.val + 1 ↔ t.val < i.val := by omega
      cases b <;> simp [mix, he, toggle, ht]
  apply evalDist_ext
  intro z
  rw [probOutput_bind_uniformBool, probOutput_bind_uniformBool, h, h]
  cases h₁ : key x i <;> cases h₂ : r i <;> simp [add_comm]

noncomputable def bias (i : Fin n) : ℝ :=
  (Pr[= true | game (source draw key view i) true (check D)]).toReal - 1/2

theorem bias_eq (i : Fin n) :
    bias draw key view D i = (Pr[= true | stage draw key view D i.val]).toReal -
      (Pr[= true | stage draw key view D (i.val+1)]).toReal := by
  have hc : correctCheck (source draw key view i) (check D) = choice draw key view D i true := by
    simp [correctCheck, source, check, choice, monad_norm]
  have hw : wrongCheck (source draw key view i) (check D) = choice draw key view D i false := by
    simp [wrongCheck, source, check, choice, monad_norm]
  rw [bias, successProbability_true, hc, hw, ← actual, ← probOutput_congr rfl
    (next draw key view D i), probOutput_bind_uniformBool, ENNReal.toReal_div,
    ENNReal.toReal_add probOutput_ne_top probOutput_ne_top, ENNReal.toReal_ofNat]
  ring

theorem sum_bias :
    ∑ i, bias draw key view D i = (Pr[= true | stage draw key view D 0]).toReal -
      (Pr[= true | stage draw key view D n]).toReal := by
  let f := fun j ↦ (Pr[= true | stage draw key view D j]).toReal
  simp_rw [bias_eq]
  rw [Finset.sum_fin_eq_sum_range, ← Finset.sum_range_sub' f n]
  apply Finset.sum_congr rfl
  intro j hj
  rw [dite_eq_left (Finset.mem_range.mp hj)]

end FormalProof4FHE.LWE.GSWOneCircular.Prediction
