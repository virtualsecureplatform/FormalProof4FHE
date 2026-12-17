import FormalProof4FHE.LWE.GSWOneCircularHintGramRound

/-! # The signed residual test for the joint GSW key -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram
open IntervalCover GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Product
open Equation (Search Input Picks substitute remainder)

theorem bound_le_total {n : ℕ} (d : ℕ) (R : Fraction.Tensor n) : bound d R ≤ total R := by
  cases d with
  | zero => exact le_rfl
  | succ d => exact min_le_left _ _

theorem accepts_old {q n m : ℕ} [NeZero q] (l : Fin m)
    (X : BatchTranscript (ZMod q) n m) (C : Equation.Certificate n m)
    (u v : Fin n) (W d E T : ℕ) (z : ℤ)
    (h : Equation.Valid l X C u v W E T) :
    Valid (substitute C z) (remainder l X C u v W) q d E T := by
  have hb := bound_le_total d (remainder l X C u v W)
  unfold total at hb
  unfold Equation.Valid at h
  simp only [Valid, substitute, Mixed.cost] at h ⊢
  rw [Nat.mul_assoc 4 q T]
  omega

variable {r : ℕ → ℕ} [∀ k, NeZero (r k)] (d : ℕ) (H : ∀ k, Search k (r k))

def applyColumn (k : ℕ) (l : Fin (r k)) (z : ℤ) : Builder (modulus k) (dimension k) (r k) :=
  fun X i j ↦
    let C := H k l z X i j
    output X (substitute C z) (remainder l X C i j (2^levelAt k))

def check (k : ℕ) (l : Fin (r k)) (z : ℤ) (X : Input k (r k)) (i j : Fin (dimension k)) :=
  let C := H k l z X i j
  Valid (substitute C z) (remainder l X C i j (2^levelAt k))
    (modulus k) d (narrowPrecision k) (precision k)

omit [∀ k, NeZero (r k)] in
theorem sound_column : Equation.Shared.Sound (r := r) (applyColumn H) (check d H) := by
  intro k l s X i j he hp
  have h := correct s X _ _ i j (2^levelAt k) d _ (precision k) he
    (Equation.substitute_form l s X (H k l (Fraction.lin s X l) X i j) i j _) hp
  simpa only [applyColumn, Nat.cast_pow, Nat.cast_ofNat] using h

noncomputable def chance := Equation.Shared.chance (r := r) (check d H)

omit [∀ k, NeZero (r k)] in
theorem chance_ge (k : ℕ) : Equation.chance H k ≤ chance d H k := by
  apply ENNReal.toReal_mono probEvent_ne_top
  apply probEvent_mono
  rintro x _ ⟨l,hl⟩
  exact ⟨l, fun i j hij ↦ accepts_old l x.2 _ _ _ _ d _ _ _ (hl i j hij)⟩

theorem circular_of_gram (P R : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hr : ∀ᶠ k in Filter.atTop, r k ≤ R.eval k)
    (hp : ∀ᶠ k in Filter.atTop, 1 ≤ ((P.eval k:ℕ):ℝ) * chance d H k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (Hint.gap (r := r) (I := Picks r) (Equation.Shared.family (r := r) (applyColumn H))
        (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) :=
  Equation.Shared.circular_of_column (r := r) (applyColumn H) (check d H)
    (sound_column d H) P R D hr hp hz hc

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram
