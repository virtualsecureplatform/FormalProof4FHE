import FormalProof4FHE.LWE.GSWOneCircularDigitOffsetHash

/-! # Native batch comparisons without reserving a source column -/

open scoped BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.DigitOffset

open OracleComp
open scoped FormalProof4FHE ENNReal
open LeftoverHash (IsTwoUniversal)
open Recycle (Table rows batch encode pack)
open HelperEntropy (high)

open DigitMix

/-! ## A common offset suffices for a lift to the native modulus -/

section

variable {p t v n r m : ℕ} [NeZero p] [NeZero t] [NeZero v]
local notation "Vec" q:arg => Recycle.Vec q n
local notation "Seed" => Table (Recycle.Vec p n) r
local notation "mag" => LatticeCrypto.centeredRepr

open GSWSelfKey Prediction Matrix TFHE.NoiseBounds
local notation "K" => Bits n
local notation "sm" => binaryEmbed

local notation "Off" => Recycle.Col p n
local notation "Src" => BatchTranscript (ZMod p) n r
local notation "Body" => Fin r → ZMod p
local notation "C" => Tape t r m

variable {q u : ℕ} [NeZero q] [NeZero u]
local notation "Q" => ZMod q
local notation "Reader" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "W" => UniformInterval.sample q

open NativeBias (uniform_average)
open NativeResize (ready loadBatch discrepancy movement widen)
open Extrapolate (score)
open NativeTriangle (move move_uniform)

/-- Sample the common offset independently, using every column for mixing. -/
def trial (u t v : ℕ) [NeZero u] [NeZero t] [NeZero v] (χ : ProbComp Q)
    (F : Reader) (X : Src) : ProbComp Bool := do
  let O ← $ᵗ Off
  let c ← $ᵗ Tape t r m
  loadBatch u χ F (assemble v O X c)

def movementCost (n r u B : ℕ) := movement n 1 u (bound n r B)

theorem lifted (hp : p = t*v) (hq : q = u*v) (R a : ℕ) (F : Reader) (s : K)
    (A : Seed) (f : Body) (B : ℕ) (hf : ∀ i, (mag (f i)).natAbs ≤ B) (O : Off) (c : C) :
    |Pr[= true | loadBatch u (W R a) F (assemble v O (encode (sm s) A f) c)].toReal -
      Pr[= true | ready u (W R a) F s (expand (mask t v) O.1 A c)].toReal| ≤
        Reduction.loss m R a (movementCost n r u B) := by
  rw [encoded]
  simp only [loadBatch,ready,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine uniform_average _ _ fun L ↦ ?_
  let Y := HelperEntropy.join q L.1 (rows (expand (mask t v) O.1 A c))
  have hh := StoredParity.Circuit.Correction.Affine.Lossy.flood R a (movementCost n r u B) (sm s ᵥ* Y)
    (discrepancy hq s L (errors v s O A f c))
    (move_le hq s L _ _ (errors_bound hp s O A f c B hf)) (fun y ↦ F (Y,y))
  simp only [NativeResize.original,widen,NativeResize.phase hq]
  simpa only [PartialSearch.event,Y] using (abs_probOutput_toReal_sub_le_tvDist _ _).trans hh

end

/-! ## The two input laws with one independent offset -/

section

variable {p t v n r m : ℕ} [NeZero p] [NeZero t] [NeZero v]
local notation "Vec" q:arg => Recycle.Vec q n
local notation "Seed" => Table (Recycle.Vec p n) r
local notation "mag" => LatticeCrypto.centeredRepr

open GSWSelfKey Prediction Matrix TFHE.NoiseBounds
local notation "K" => Bits n
local notation "sm" => binaryEmbed

local notation "Off" => Recycle.Col p n
local notation "Src" => BatchTranscript (ZMod p) n r
local notation "Body" => Fin r → ZMod p

variable {q u : ℕ} [NeZero q] [NeZero u]
local notation "Q" => ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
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
    |(𝔼 A, Pr[= true | trial u t v (W R h) (move F (Z A)) (encode (sm s) A f)].toReal) -
      𝔼 A, score (Tangent.Twin.fixed (W R h) m s) (move F (Z A))| ≤
        Reduction.loss m R h (movementCost n r u B) + cost t r m (Fintype.card (Vec v)) := by
  let K' := fun (A : Seed) ↦ ready (v := v) u (W R h) (move F (Z A)) s
  have hh := extract (mask_shifts hp hp' ht) K'
  simp only [K',NativeResize.lifted_mask hq] at hh
  simp only [trial,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rw [Finset.expect_comm]
  have he (G : Vec p → ℝ) : (𝔼 O : Off, G O.1) = 𝔼 A, G A := by
    rw [NativePad.avg_prod]
    simp only [Finset.expect_const Finset.univ_nonempty]
  rw [← he] at hh
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ hh)
  refine uniform_average _ _ fun O ↦ ?_
  refine uniform_average _ _ fun A ↦ ?_
  exact uniform_average _ _ (lifted hp hq R h (move F (Z A)) s A f B hf O)

theorem uniform (hp : p = t*v) (hp' : p = 2^b) (ht : t = 2^a) (hq : q = u*v)
    (χ : ProbComp Q) (F : Reader) (Z : Src → Raw) :
    |(𝔼 X, Pr[= true | trial u t v χ (move F (Z X)) X].toReal) -
      score ($ᵗ Raw) F| ≤ cost t r m (Fintype.card Col) := by
  let K' := fun (A : Table Off r) (Y : Table Col m) ↦
    loadBatch u χ (move F (Z (pack A))) (pack Y)
  have hi (A : Table Off r) :
      (𝔼 Y, Pr[= true | K' A Y].toReal) = score ($ᵗ Raw) F := by
    rw [← move_uniform F (Z (pack A)),← NativeResize.lift_fair hq χ]
    exact Fintype.expect_equiv pack _ _ fun _ ↦ rfl
  have hh := extract (column_shifts hp hp' ht) K'
  simp_rw [hi] at hh
  simp only [K',packed,Finset.expect_const Finset.univ_nonempty] at hh
  simp only [trial,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine le_trans (le_of_eq (congrArg abs (congrArg₂ (· - ·) ?_ rfl))) hh
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun O _ ↦ ?_
  exact (Fintype.expect_equiv pack _ _ fun _ ↦ rfl).symm

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitOffset
