import FormalProof4FHE.LWE.GSWOneCircularMaskTransportMedianApprox

/-! # A fixed-pair search with automatic row offsets, diagonal, skew and modular lifts -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.WeightTicket.Median
open Mixed.Normal

variable {q n r : ℕ} [NeZero q] (X : BatchTranscript (ZMod q) n r)
  (D : Data n r) (u v : Fin n) (W : ℕ)

def finish : Hint.Equation.Certificate n r :=
  let c := choose X D u v W
  eliminate X D u v W c.pivot c.scalar

def base (E : ℕ) := q * ((∑ a, Fraction.charge n E (D.digits a)) +
  ∑ i, ∑ j, (D.B i j).natAbs * E) + (q + n*q)

def Fits (E T : ℕ) :=
  4 * base (q := q) D E + objective X D u v W ≤ 4*q*T

theorem valid_iff (E T : ℕ) :
    Valid X (finish X D u v W) u v W 0 E T ↔ Fits X D u v W E T := by
  rw [finish, cost_iff]
  simp only [Fits, base, objective, score, Hint.Gram.bound, choose]
  omega

theorem accepts_pivot (E T : ℕ) (t : Fin n) (x : ℤ)
    (hp : Valid X (eliminate X D u v W t x) u v W 0 E T) :
    Fits X D u v W E T := by
  rw [cost_iff] at hp
  unfold Fits base
  have h := least X D u v W t x
  rw [Hint.Gram.bound] at hp
  omega

theorem accepts_offsets (E T : ℕ) (C : Hint.Equation.Certificate n r)
    (hc : forget C.mixed = D)
    (hp : 4 * base (q := q) D E + 3 * Hint.Gram.total (remainder X C u v W) ≤ 4*q*T) :
    Fits X D u v W E T := by
  subst D
  exact (Nat.add_le_add_left (approx X C u v W) _).trans hp

theorem accepts_mixed (E T : ℕ) (C : Mixed.Witness n r)
    (hc : forget C = D) (hp : Mixed.Valid X C u v W E T) :
    Fits X D u v W E T := by
  refine accepts_offsets X D u v W E T ⟨C,0⟩ hc ?_
  subst D
  simp only [base, forget, Hint.Gram.total, remainder, Pi.zero_apply, add_zero]
  unfold Mixed.Valid Mixed.cost at hp
  rw [Nat.mul_assoc 4 q T]
  omega

end FormalProof4FHE.LWE.GSWOneCircular.WeightTicket.Median

namespace FormalProof4FHE.LWE.GSWOneCircular.WeightTicket.Median
open IntervalCover Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open WeakCompiler (candidate)

variable {r : ℕ → ℕ} (H : ∀ k, Fraction.Masks k (r k) → Mixed.Normal.Data (dimension k) (r k))

def automatic (k : ℕ) : Choose k (r k) := fun A ↦
  choose (A,0) (H k A) (first k) (second k) (2^levelAt k)

def passesData (k : ℕ) (A : Fraction.Masks k (r k)) :=
  Fits (A,0) (H k A) (first k) (second k) (2^levelAt k) (narrowPrecision k) (precision k)

instance (k : ℕ) : DecidablePred (passesData H k) := fun _ ↦ by
  unfold passesData Fits
  infer_instance

theorem circular_of_data (P : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hp : Frequent (r := r) (passesData H) P)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (Hint.gap (r := rows r P) (I := Index)
      (compilation 0 (automatic H) P) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine circular_of_certificates 0 (complete (automatic H)) P D ?_ hz hc
  filter_upwards [hp] with k hk
  have he : passes 0 (complete (automatic H)) k = passesData H k := by
    funext A
    exact propext (valid_iff (A,0) (H k A) _ _ _ _ _)
  rw [he]
  exact hk

end FormalProof4FHE.LWE.GSWOneCircular.WeightTicket.Median
