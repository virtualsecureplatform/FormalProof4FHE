import FormalProof4FHE.LWE.GSWOneCircularDigitMixBatch

/-! # Reusing the public seed after expanding a short batch -/

open scoped BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.DigitMix

open OracleComp
open scoped FormalProof4FHE ENNReal
open LeftoverHash (IsTwoUniversal)
open Recycle (Table rows batch encode pack)
open HelperEntropy (high)

/-! ## Lifting the extracted batch and adding the original wide error -/

section

variable {p t v n r m : ℕ} [NeZero p] [NeZero t] [NeZero v]
local notation "V" => ZMod v
local notation "Vec" q:arg => Recycle.Vec q n
local notation "Seed" => Table (Recycle.Vec p n) (r+1)
local notation "mag" => LatticeCrypto.centeredRepr

open GSWSelfKey Prediction Matrix TFHE.NoiseBounds
local notation "K" => Bits n
local notation "sm" => binaryEmbed

variable {q u : ℕ} [NeZero q] [NeZero u]
local notation "Q" => ZMod q
local notation "Small" => BatchTranscript (ZMod p) n (r+1)
local notation "Body" => Fin (r+1) → ZMod p
local notation "C" => Tape t r m
local notation "Reader" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "W" => UniformInterval.sample q

open NativeBias (uniform_average)
open NativeResize (ready loadBatch discrepancy movement widen)
open Extrapolate (score)
open NativeTriangle (move move_uniform)

def liftTest (u t v : ℕ) [NeZero u] [NeZero t] [NeZero v] (χ : ProbComp Q)
    (F : Reader) (X : Small) : ProbComp Bool := do
  let c ← $ᵗ Tape t r m
  loadBatch u χ F (recycle v X c)

theorem move_le (hq : q = u*v) (s : K) (L : BatchTranscript (ZMod u) n m)
    (e : Fin m → V) (B : ℕ) (he : ∀ j, (mag (e j)).natAbs ≤ B) (j : Fin m) :
    (mag (discrepancy hq s L e j)).natAbs ≤ movement n 1 u B := by
  rw [discrepancy,Pi.sub_apply,movement,one_mul]
  refine (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add
    ((centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add
      ((centeredRepr_natCast_natAbs_le _).trans (L.2 j).val_lt.le)
      ((HelperEntropy.high_bound hq _).trans (Nat.mul_le_mul_left _ (he j))))) ?_)
  exact HelperEntropy.inner_bound s _ u (fun i j ↦
    (centeredRepr_natCast_natAbs_le _).trans (L.1 i j).val_lt.le) j

def shiftBound (n r u B : ℕ) := movement n 1 u (noise n r B)

theorem lifted (hp : p = t*v) (hq : q = u*v) (R a : ℕ) (F : Reader) (s : K)
    (A : Seed) (f : Body) (B : ℕ) (hf : ∀ i, (mag (f i)).natAbs ≤ B) (c : C) :
    |Pr[= true | loadBatch u (W R a) F (recycle v (encode (sm s) A f) c)].toReal -
      Pr[= true | ready u (W R a) F s (many (mask t v) A c)].toReal| ≤
        Reduction.loss m R a (shiftBound n r u B) := by
  rw [encode_many]
  simp only [loadBatch,ready,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine uniform_average _ _ fun L ↦ ?_
  let Y := HelperEntropy.join q L.1 (rows (many (mask t v) A c))
  have hh := StoredParity.Circuit.Correction.Affine.Lossy.flood R a (shiftBound n r u B) (sm s ᵥ* Y)
    (discrepancy hq s L (residual v s A f c))
    (move_le hq s L _ _ (residual_bound hp s A f c B hf)) (fun y ↦ F (Y,y))
  simp only [NativeResize.original,widen,NativeResize.phase hq]
  simpa only [PartialSearch.event,Y] using (abs_probOutput_toReal_sub_le_tvDist _ _).trans hh

end

/-! ## The two input laws with a translation depending on the entire seed -/

section

variable {p t v n r m : ℕ} [NeZero p] [NeZero t] [NeZero v]
local notation "Vec" q:arg => Recycle.Vec q n
local notation "Seed" => Table (Recycle.Vec p n) (r+1)
local notation "mag" => LatticeCrypto.centeredRepr

open GSWSelfKey Prediction Matrix TFHE.NoiseBounds
local notation "K" => Bits n
local notation "sm" => binaryEmbed

variable {q u : ℕ} [NeZero q] [NeZero u]
local notation "Q" => ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Small" => BatchTranscript (ZMod p) n (r+1)
local notation "Body" => Fin (r+1) → ZMod p
local notation "Reader" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "W" => UniformInterval.sample q
local notation "Col" => Recycle.Col v n

open NativeBias (uniform_average)
open NativeResize (ready loadBatch discrepancy movement widen)
open Extrapolate (score)
open NativeTriangle (move move_uniform)

variable {a b : ℕ}

theorem seed (hp : p = t*v) (hp' : p = 2^b) (ht : t = 2^a) (hq : q = u*v)
    (R h : ℕ) (F : Reader) (Z : Seed → Raw) (s : K) (f : Body)
    (B : ℕ) (hf : ∀ i, (mag (f i)).natAbs ≤ B) :
    |(𝔼 A, Pr[= true | liftTest u t v (W R h) (move F (Z A)) (encode (sm s) A f)].toReal) -
      𝔼 A, score (Tangent.Twin.fixed (W R h) m s) (move F (Z A))| ≤
        Reduction.loss m R h (shiftBound n r u B) + cost t r m (Fintype.card (Vec v)) := by
  let K' := fun (A : Seed) ↦ ready (v := v) u (W R h) (move F (Z A)) s
  have hh := mixed (mask_shifts hp hp' ht) K'
  simp only [K',NativeResize.lifted_mask hq] at hh
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ hh)
  refine uniform_average _ _ fun A ↦ ?_
  simp only [liftTest,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact uniform_average _ _ (lifted hp hq R h (move F (Z A)) s A f B hf)

theorem uniform (hp : p = t*v) (hp' : p = 2^b) (ht : t = 2^a) (hq : q = u*v)
    (χ : ProbComp Q) (F : Reader) (Z : Small → Raw) :
    |(𝔼 X, Pr[= true | liftTest u t v χ (move F (Z X)) X].toReal) -
      score ($ᵗ Raw) F| ≤ cost t r m (Fintype.card Col) := by
  let K' := fun (A : Table (Recycle.Col p n) (r+1)) (Y : Table Col m) ↦
    loadBatch u χ (move F (Z (pack A))) (pack Y)
  have hi (A : Table (Recycle.Col p n) (r+1)) :
      (𝔼 Y, Pr[= true | K' A Y].toReal) = score ($ᵗ Raw) F := by
    rw [← move_uniform F (Z (pack A)),← NativeResize.lift_fair hq χ]
    exact Fintype.expect_equiv pack _ _ fun _ ↦ rfl
  have hh := mixed (column_shifts hp hp' ht) K'
  simp_rw [hi] at hh
  simp only [K',pack_many,Finset.expect_const Finset.univ_nonempty] at hh
  simp only [liftTest,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine le_trans (le_of_eq (congrArg abs (congrArg₂ (· - ·) ?_ rfl))) hh
  exact (Fintype.expect_equiv pack _ _ fun _ ↦ rfl).symm

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitMix
