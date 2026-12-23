import FormalProof4FHE.LWE.GSWOneCircularHintLineTable
import FormalProof4FHE.LWE.GSWOneCircularHintCoverage

/-! # Retrying a fixed-pair certificate with a common transformed mask -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Retry
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Product
open Blocks Pair LatticeCrypto TFHE.NoiseBounds

def left {q n m : ℕ} (f : ZMod q → ℤ) (X : BatchTranscript (ZMod q) n (m+1)) :=
  fun i ↦ f (X.1 i 0)

theorem shared {q n r m : ℕ} (f : ZMod q → ℤ) (s : Fin n → Bool)
    (X : BatchTranscript (ZMod q) n (m*r+1)) (σ : Equiv.Perm (Fin n)) (b : Fin m) :
    scalar (s ∘ σ) (left f (slice (r := r) (act σ X) b)) = scalar s (left f X) := by
  simpa [scalar, left, slice, position, act, rows, Carry.bit] using
    Equiv.sum_comp σ (fun i ↦ Carry.bit s i * f (X.1 i 0))

abbrev Search (k r : ℕ) :=
  Input k (r+1) → Mixed.Witness (dimension k) (r+1) × (Fin (r+1) → ℤ)

variable {r : ℕ → ℕ} (f : ∀ k, ZMod (modulus k) → ℤ)
  (H : ∀ k, Search k (r k)) (L : ℕ → ℕ) (P : Polynomial ℕ)

def check (k : ℕ) (X : Input k (r k+1)) :=
  let C := H k X
  (∑ t, (C.2 t).natAbs * narrowPrecision k) ≤ L k ∧
    Valid X C.1 (first k) (second k) (2^IntervalCover.levelAt k)
      (left (f k) X) C.2 (narrowPrecision k) (IntervalCover.precision k / 2)

instance (k : ℕ) : DecidablePred (check f H L k) := fun X ↦ by
  unfold check Valid
  infer_instance

def passesAt (k : ℕ) (x : Draw (modulus k) (dimension k) (r k+1)) :=
  check f H L k x.2

def both (k : ℕ) (X : Input k (r k+1)) :=
  let C := H k X
  (Mixed.output X (extend C.1 (left (f k) X) C.2), slope X C.2)

def acceptedAt (k : ℕ) (X : Input k (size r P k)) :=
  Finset.univ.filter fun b : Fin (trials P k) ↦ check f H L k (slice X b)

def chooseAt (k : ℕ) (X : Input k (size r P k)) :=
  if h : (acceptedAt f H L P k X).Nonempty then
    both f H k (slice X ((acceptedAt f H L P k X).min' h))
  else 0

def baseAt (k : ℕ) : Builder (modulus k) (dimension k) (size r P k) :=
  expand (first k) (second k) fun X ↦ (chooseAt f H L P k X).1

def slopeAt (k : ℕ) : Builder (modulus k) (dimension k) (size r P k) :=
  expand (first k) (second k) fun X ↦ (chooseAt f H L P k X).2

theorem select (k : ℕ) (s : Fin (dimension k) → Bool) (X : Input k (size r P k))
    (i j : Fin (dimension k))
    (hp : ¬ nonePass (rotated (passesAt f H L k) (first k) (second k) i j)
      (trials P k) (s,X)) :
    let σ := Pair.move (first k) (second k) i j
    ∃ b : Fin (trials P k),
      check f H L k (slice (act σ X) b) ∧
      chooseAt f H L P k (act σ X) = both f H k (slice (act σ X) b) := by
  let σ := Pair.move (first k) (second k) i j
  let J := acceptedAt f H L P k (act σ X)
  have hn : J.Nonempty := by
    apply Classical.byContradiction
    intro h
    apply hp
    intro b hb
    apply h
    exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
  refine ⟨J.min' hn,(Finset.mem_filter.mp (J.min'_mem hn)).2, ?_⟩
  exact dite_eq_left hn

theorem sound (k : ℕ) (s : Fin (dimension k) → Bool) (X : Input k (size r P k))
    (he : ∀ a, (Carry.error s X a).natAbs ≤ narrowPrecision k)
    (hp : covered (passesAt f H L k) (first k) (second k) (trials P k) (s,X)) :
    fitsLine (baseAt f H L P) (slopeAt f H L P) L k (s,X) := by
  let z : ZMod (modulus k) := scalar s (left (f k) X)
  refine ⟨z.val,z.val_lt,?_⟩
  intro i j hij
  let σ := Pair.move (first k) (second k) i j
  obtain ⟨hi,hj⟩ := move_apply _ _ i j (distinct k) hij
  obtain ⟨b,hb,hc⟩ := select f H L P k s X i j (hp i j hij)
  let Y := slice (r := r k) (act σ X) b
  let C := H k Y
  have hy (a : Fin (r k+1)) : (Carry.error (s ∘ σ) Y a).natAbs ≤ narrowPrecision k := by
    unfold Y
    rw [error_slice]
    simp only [Carry.error, act, mask_eq]
    exact he _
  have hg := (centeredRepr_intCast_natAbs_le (q := modulus k) (drift (s ∘ σ) Y C.2)).trans
    ((drift_bound (s ∘ σ) Y C.2 _ hy).trans hb.1)
  rw [← slope_value] at hg
  have ht := correct (s ∘ σ) Y C.1 (first k) (second k) (2^IntervalCover.levelAt k)
    (left (f k) Y) C.2 _ _ hy hb.2
  rw [show scalar (s ∘ σ) (left (f k) Y) = scalar s (left (f k) X) from
    shared (f k) s X σ b, Nat.cast_pow, Nat.cast_ofNat] at ht
  have hu := (Nat.mul_le_mul_left 2 ht).trans (Nat.mul_div_le (IntervalCover.precision k) 2)
  simp only [baseAt, slopeAt, expand, hc, pull_value, ZMod.natCast_zmod_val]
  simpa only [both, C, Y, z, σ, GSWSelfKey.binaryEmbed, Function.comp_apply, hi, hj]
    using! And.intro hg hu

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Retry
