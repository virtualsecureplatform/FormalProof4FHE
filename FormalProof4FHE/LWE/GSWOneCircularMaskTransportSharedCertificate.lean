import FormalProof4FHE.LWE.GSWOneCircularMaskTransportSharedTrials
import FormalProof4FHE.LWE.GSWOneCircularHintGramFamily
import FormalProof4FHE.LWE.GSWOneCircularMixedNormal

/-! # Free row offsets in the two-digit residual from a shared Hamming weight -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.WeightTicket
open Carry Fraction Product
open Hint.Equation (substitute substitute_entry)
open Mask.Transport.Layer (ticket supportSet)

variable {q n r : ℕ} [NeZero q] (s : Fin n → Bool)
  (X : BatchTranscript (ZMod q) n r) (C : Hint.Equation.Certificate n r)
  (u v : Fin n) (W : ℕ)

def remainder : Fraction.Tensor n := fun i j ↦
  Mixed.residual X C.mixed u v W i j + C.multiplier i

theorem weight_eq : ((ticket s).val : ℤ) = ∑ i, bit s i := by
  change ((supportSet s).card : ℤ) = _
  simp [bit, supportSet]

omit [NeZero q] in
theorem substitute_weight :
    form s (Mixed.residual X (substitute C (ticket s).val) u v W) =
      form s (remainder X C u v W) := by
  have hb (i : Fin n) : bit s i * bit s i = bit s i := by
    cases h : s i <;> simp [bit, h]
  simp only [form, substitute_entry, remainder, mul_add, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hb, weight_eq,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

def Valid (d E T : ℕ) :=
  Hint.Gram.Valid C.mixed (remainder X C u v W) q d E T

def output (w : Fin (n+1)) :=
  Hint.Gram.output X (substitute C w.val) (remainder X C u v W)

theorem correct (d E T : ℕ) (he : ∀ a, (error s X a).natAbs ≤ E)
    (hp : Valid X C u v W d E T) :
    (LatticeCrypto.centeredRepr (value (GSWSelfKey.binaryEmbed s) (output X C u v W (ticket s)) +
      (W : ZMod q) * GSWSelfKey.binaryEmbed s u * GSWSelfKey.binaryEmbed s v)).natAbs ≤ T :=
  Hint.Gram.correct s X _ _ u v W d E T he (substitute_weight s X C u v W) hp

open IntervalCover Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

abbrev Search (k m : ℕ) := Fraction.Masks k m → Hint.Equation.Certificate (dimension k) m

end FormalProof4FHE.LWE.GSWOneCircular.WeightTicket

namespace FormalProof4FHE.LWE.GSWOneCircular.WeightTicket
open IntervalCover Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open WeakCompiler (candidate)

variable {r : ℕ → ℕ} (d : ℕ) (H : ∀ k, Search k (r k))

def passes (k : ℕ) (A : Fraction.Masks k (r k)) :=
  Valid (A,0) (H k A) (first k) (second k) (2^levelAt k) d (narrowPrecision k) (precision k)

instance (k : ℕ) : DecidablePred (passes d H k) := fun A ↦ by
  unfold passes Valid Hint.Gram.Valid
  infer_instance

def attempt (k : ℕ) (w : Index k) : Algorithm k (r k) := fun X ↦
  output X (H k X.1) (first k) (second k) (2^levelAt k) w

theorem sound : Sound (r := r) (passes d H) (attempt H) := by
  intro k s X he hp hf
  have h := correct s X (H k X.1) (first k) (second k) (2^levelAt k)
    d _ (precision k) he hp
  apply Nat.not_lt_of_ge h
  simpa only [Pair.fails, attempt, Nat.cast_pow, Nat.cast_ofNat] using hf

theorem circular_of_certificates (P : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hp : Frequent (r := r) (passes d H) P)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (Hint.gap (r := rows r P) (I := Index)
      (plans (select (passes d H) (attempt H) P)) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) :=
  circular_of_trials (r := r) (passes d H) (attempt H) P (sound d H) hp D hz hc

end FormalProof4FHE.LWE.GSWOneCircular.WeightTicket
