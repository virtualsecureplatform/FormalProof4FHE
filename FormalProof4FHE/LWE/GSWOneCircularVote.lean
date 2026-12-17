import FormalProof4FHE.LWE.GSWOneCircularSpanMoment

/-! # Decoding one bit with guessed signs for a random affine family -/

open OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Span
open BoundedMoment

abbrev F₂ := ZMod 2
def code (b : Bool) : F₂ := if b then 1 else 0

variable {G : Type} [AddCommGroup G] [Fintype G] [SampleableType G]
  (m : ℕ) (F : G → ProbComp Bool) (L : G →+ F₂)

def agreement (x : G) : ProbComp Bool := (fun b ↦ decide (code b = L x)) <$> F x

def raw (x : G) (R : Seed G m) : ProbComp (Fin (2^m) → Bool) :=
  Fin.mOfFn (2^m) fun i ↦ F (atIndex R i + x)

def labelled (g : Seed F₂ m) (v : Fin (2^m) → Bool) (i : Fin (2^m)) :=
  decide (code (v i) = atIndex g i)

def guess (R : Seed G m) : Seed F₂ m := (L R.1, fun j ↦ L (R.2 j))

def corrected (b : Bool) (v : Fin (2^m) → Bool) := fun i ↦ xor b (v i)

theorem code_eq (z : F₂) (b c : Bool) :
    xor b (decide (code c = z)) = decide (code c = z + code b) := by
  revert z b c
  decide

omit [Fintype G] in
theorem labelled_law (x : G) (b : Bool) (hb : L x = code b) :
    evalDist (do
        let R ← $ᵗ Seed G m
        let v ← raw m F x R
        pure (corrected m b (labelled m (guess m L R) v))) =
      evalDist (answers m (agreement F L)) := by
  let E := Equiv.addRight ((x,0) : Seed G m)
  unfold answers
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun R ↦ ?_
  have hx (i : Fin (2^m)) : atIndex (E R) i = atIndex R i + x := by
    rw [show E R = R + (x,0) from rfl, linear]
    simp [atIndex]
  let f := fun (i : Fin (2^m)) (v : Bool) ↦ decide (code v = L (atIndex R i + x))
  have hf (v : Fin (2^m) → Bool) :
      corrected m b (labelled m (guess m L R) v) = fun i ↦ f i (v i) := by
    funext i
    simp only [corrected, labelled, guess, map_label, f, map_add, hb, code_eq]
  simp only [hf, hx, agreement]
  have hm := FiniteProduct.map_fin_mOfFn (2^m) (fun i ↦ F (atIndex R i + x)) f
  rw [map_eq_bind_pure_comp] at hm
  rw [show (raw m F x R >>= fun v ↦ pure fun i ↦ f i (v i)) = _ from hm]

def majority (o : Bool) (v : Fin (2^m) → Bool) : Bool :=
  decide (vote o * (∑ i, vote (v i)) < 0)

def output (R : Seed G m) (g : Seed F₂ m) (o : Bool) (x : G) : ProbComp Bool :=
  (fun v ↦ majority m o (labelled m g v)) <$> raw m F x R

noncomputable def total (v : Fin (2^m) → Bool) := ∑ i, (vote (v i) : ℝ)

theorem sign_corrected (b : Bool) (v : Fin (2^m) → Bool) :
    total m (corrected m b v) = if b then -total m v else total m v := by
  cases b
  · simp [total, corrected]
  · have he (i : Fin (2^m)) : vote (xor true (v i)) = -vote (v i) := by cases v i <;> rfl
    unfold total corrected
    simp only [he, Int.cast_neg, Finset.sum_neg_distrib, ite_true]

theorem miss_sign (μ : ℝ) (o : Bool) (ho : o = decide (0 ≤ μ))
    (b : Bool) (v : Fin (2^m) → Bool) (hm : majority m o v ≠ b) :
    total m (corrected m b v) * μ ≤ 0 := by
  have he : total m v = ((∑ i, vote (v i) : ℤ) : ℝ) := by simp [total]
  rw [sign_corrected, he]
  cases o <;> cases b <;> simp [majority, vote] at hm ho ⊢
  · exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hm.le) ho.le
  · exact mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast hm) ho.le
  · exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm.le) ho
  · exact mul_nonneg (by exact_mod_cast hm) ho

end FormalProof4FHE.LWE.GSWOneCircular.Span
