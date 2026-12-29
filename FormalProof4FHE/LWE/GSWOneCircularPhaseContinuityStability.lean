import FormalProof4FHE.LWE.GSWOneCircularChosenCorrectionSecurity

/-! # Stability of conditional scores under bounded simultaneous shifts -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseContinuity
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open Mini.Remix (index_negligible)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open VectorOnly (useRange)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open GSWQuadraticPreimageGSW
open NativeTriangle (move)
open HelperEntropy (modulus_split)

/-! ## An additive modulus of continuity for the conditional correction score -/

section

variable {q p l n d o : ℕ} [NeZero q] [NeZero p] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "Body" => Fin (d.choose 2) → ZMod p
local notation "Tri" => BatchTranscript (ZMod p) d (d.choose 2)
local notation "Funs" => BatchTranscript (ZMod q) d (errorCount g n pub) → ProbComp Bool
local notation "K" => Core.compiler e a g pub
local notation "part" => NativeTriangle.correction e g pub a l
local notation "mag" => LatticeCrypto.centeredRepr

theorem change (hl : q = l*p) (R t B : ℕ)
    (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * (l*B) ≤ 2^a)
    (F : Funs) (s : Bits d) (v w : Body) (hv : ∀ i, (mag ((v-w) i)).natAbs ≤ B) :
    |score (BareTriangle.output e g pub R t s false) (move F (part (0,v))) -
      score (BareTriangle.output e g pub R t s false) (move F (part (0,w)))| ≤
        Reduction.loss M R t (2^a) := by
  let X : Tri := encode (binaryEmbed s) 0 (v-w)
  let U : Tri := (0,w)
  have hd : (0,v) = X + U := by
    change (0,v) = ((0 : Matrix (Fin d) (Fin (d.choose 2)) (ZMod p)),
      binaryEmbed s ᵥ* 0 + (v-w)) + (0,w)
    simp
  have he : move F (part (0,v)) = move (move F (part U)) (part X) := by
    rw [hd,TableShift.correction_add e g pub a hl]
    funext Y
    simp [move,add_assoc]
  rw [he,← SplitSeed.fixed e g pub]
  have hx := NativeTriangle.raise_real hl s 0 (v-w)
  change NativeTriangle.raiseBatch q l X = _ at hx
  unfold NativeTriangle.correction
  rw [hx]
  refine NativeTriangle.compiled_bound K 0 R t _ s _ (2^a) ?_
  exact BareTriangle.ordinary_bound e g pub a _ _ _ hs (fun i ↦
    (HelperEntropy.high_bound hl _).trans (Nat.mul_le_mul_left _ (hv i)))

end

/-! ## Stability at native parameters under arbitrary simultaneous shifts -/

section

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "Ks" => Bits (m.len k)
local notation "O" => ViewObserver k

local notation "Bodies" => TableSeed.Errors m k
local notation "center" D:arg s:arg v:arg => PhaseLink.center m k D s v

local notation "mag" => LatticeCrypto.centeredRepr
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "E" => NativeTriangle.split m k
local notation "reduce" => Restriction.reduce (NativeTriangle.split m k) (native k) (publicSamples k)
local notation "rand" => SparseFlip.randomize k
local notation "rad" => wideRadius k
local notation "retry" => retries k
local notation "a" => cutoff k
local notation "err" => Reduction.loss (count k) (wideRadius k) (retries k) (2^cutoff k)

def Near (v w : Bodies) : Prop :=
  ∀ i, (mag ((v-w) i)).natAbs ≤ 2^idx

theorem stable (hk : idx ≤ k) (D : O) (s : Ks) (v w : Bodies) (hv : Near m k v w) :
    |center D s v - center D s w| ≤ err := by
  have h := change E g pub a (modulus_split k hk) rad retry (2^idx)
    (AlternatingHint.scales_high k hk) (reduce (rand D)) s v w hv
  rw [TableShift.jury_score,TableShift.jury_score] at h
  exact h

theorem small : negligible (fun i ↦ ENNReal.ofReal
    (Reduction.loss (count i) (wideRadius i) (retries i) (2^cutoff i))) := by
  have ht := scaled (rowPolynomial * (NativeTriangle.cap+2))
    (index_negligible DiscreteGaussianTail.half_pow_negligible)
  refine negligible_of_eventuallyLE ?_ ht
  filter_upwards [smaller] with i hi
  apply ENNReal.ofReal_le_ofReal
  simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,
    rowPolynomial_eval,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using
      NativeTriangle.flood i hi _ (NativeTriangle.compiler_error i hi)

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseContinuity
