import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackDegreeBound

/-! # Interpolating a nonlinear response and correcting its constant term -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Interpolation
open Prediction

variable {n : ℕ} (g : Map n)

def fit : List (Fin n) → Map n
  | [] => fun _ ↦ g (origin n)
  | i :: I => fun x l ↦ fit I x l ^^ (x i && (g (origin n) l ^^ g (unit i) l))

def model (a : Bits n) : Map n :=
  fun x ↦ mix (fit g (indices n) x) (fit g (indices n) a) (g a)

theorem flat_fit (I : List (Fin n)) : Flat (fit g I) := by
  induction I with
  | nil =>
    intro x y z
    funext l
    simp [fit,mix]
  | cons i I ih =>
    intro x y z
    funext l
    have hb (a b c d e f u : Bool) :
        ((a ^^ b ^^ c) ^^ ((d ^^ e ^^ f) && u)) =
          ((a ^^ (d && u)) ^^ (b ^^ (e && u)) ^^ (c ^^ (f && u))) := by decide +revert
    simp only [fit,ih x y z,mix]
    exact hb _ _ _ _ _ _ _

theorem flat (a : Bits n) : Flat (model g a) := by
  intro x y z
  funext l
  simp [model,flat_fit g (indices n) x y z,mix,Bool.xor_left_comm,Bool.xor_comm]

theorem through (s : Bits n) : model g s s = g s := by
  funext i
  simp [model,mix]

theorem anchor {s a : Bits n} (h : model g s a = g a) : model g a = model g s := by
  funext x i
  change (fit g _ x i ^^ fit g _ a i ^^ g a i) = _
  rw [← h]
  simp [model,mix,Bool.xor_left_comm,Bool.xor_comm]

def agrees (s x : Bits n) := decide (model g s x = g x)
def inside (s x : Bits n) := agrees g s (solve (model g s) x)

noncomputable def average (s : Bits n) :=
  𝔼 a, Sampler.credit g (solve (model g a)) s

theorem lower (s : Bits n) (hs : g s = s) :
    Degree.mass (agrees g s) * Degree.mass (inside g s) ≤ average g s := by
  have hm : model g s s = s := (through g s).trans hs
  have hf := flat g s
  have hb : Sampler.Balanced (solve (model g s)) s :=
    fun a ↦ (equal hf hm (fixed hf hm a)).symm
  have he : Degree.mass (inside g s) = Sampler.density g (solve (model g s)) := by
    apply Finset.expect_congr rfl
    intro x _
    simp only [Degree.bit,inside,agrees,decide_eq_true_eq,fixed hf hm]
    exact if_congr eq_comm rfl rfl
  unfold average
  rw [he,Degree.mass,Finset.expect_mul]
  apply Finset.expect_le_expect
  intro a _
  by_cases ha : model g s a = g a
  · simp only [Degree.bit,agrees,decide_eq_true_eq,ha,ite_true,one_mul,anchor g ha]
    exact le_of_eq (by rw [Sampler.credit,ite_eq_left hb])
  simp only [Degree.bit,agrees,decide_eq_true_eq,ite_eq_right ha,zero_mul]
  exact Sampler.positive _ _ _

def Covered (b : ℕ) (s : Bits n) :=
  Degree.Certificate b (agrees g s) ∧ Degree.Certificate b (inside g s)

theorem covered (s : Bits n) (hs : g s = s) (b : ℕ) (hc : Covered g b s) :
    1 ≤ ((b:ℝ) * b) * average g s := by
  have h := Degree.lower _ _ hc.1
  have h' := Degree.lower _ _ hc.2
  apply le_trans _ (mul_le_mul_of_nonneg_left (lower g s hs) (by positivity))
  rw [mul_mul_mul_comm]
  exact one_le_mul_of_one_le_of_one_le h h'

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Interpolation
