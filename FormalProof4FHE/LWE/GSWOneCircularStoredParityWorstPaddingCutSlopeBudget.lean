import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeReconstruction

/-! # Error budget for combining polynomially spaced pairs of answers -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public.Slope

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


theorem budget (M : Polynomial ℕ) :
    ∀ᶠ i in atTop, (width i - cutoff i)*(2*M.eval i*(rootFactor i+rootFactor i)) +
      M.eval i ≤ tolerance i := by
  filter_upwards [root_dominates (2*(Polynomial.X+1)*(4*M)+M),eventually_ge_atTop 4]
    with i h hi
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_one,Polynomial.eval_X] at h
  rw [Disclosure.Selective.Counts.high_width i (by omega),scale]
  have hh : 2*Nat.sqrt i ≤ i := by nlinarith [Nat.sqrt_le' i]
  have hp : 1 ≤ rootFactor i := Nat.succ_le_of_lt (by unfold rootFactor; positivity)
  calc
    _ ≤ 2*(i+1)*(2*M.eval i*(rootFactor i+rootFactor i)) + M.eval i*rootFactor i :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hp) _
    _ = (2*(i+1)*(4*M.eval i)+M.eval i)*rootFactor i := by ring
    _ ≤ rootRadius i * rootFactor i := Nat.mul_le_mul_right _ h
    _ = _ := by
      rw [rootRadius,rootFactor,← pow_add,tolerance]
      congr 1
      omega

theorem accurate_build (hk : 1 ≤ k) (h : Room) (j : Edge k) (s : Secret l)
    (m : ℕ) (hm : 1 ≤ m) (hc : w*(2*m*(rootFactor k+rootFactor k))+m ≤ tolerance k)
    (d : ℕ → ℕ) (hd : ∀ t < w, 1 ≤ d t ∧ d t ≤ m)
    (c a : ℕ → T) (X Y : ℕ → Equation k)
    (hx : ∀ t < w, fits k (liftBits k h s) j (c t) (a t) (rootFactor k) (X t))
    (hy : ∀ t < w, fits k (liftBits k h s) j (c t)
      (a t + ((stepWeight k t*d t:ℕ):T)) (rootFactor k) (Y t)) :
    accurate k h j s (build k d (fun t ↦ Y t-X t) w) :=
  (finish k hk _ _ _ _ _ _ hm hd (fun t ht ↦
    difference k _ _ _ _ _ _ _ _ _ (hx t ht) (hy t ht))).trans hc

end Mini.Remix.Roll.Wet.Public.Slope

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
