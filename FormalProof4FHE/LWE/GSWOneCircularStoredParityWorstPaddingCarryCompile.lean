import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCarryGates

/-! # Compiling a proposed relation on the same ordinary LWE draw -/

open OracleComp Matrix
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
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
local notation "ww" => (w+w)

abbrev Mixer := Batch k → Relations k

def readyMix (C : Mixer k) (a : ℕ) :=
  ∀ j l, Has raw ww (fun X ↦ C X j l) a

def mixProposal (H : Builder k) (C : Mixer k) (d : Labels k) : Proposal k :=
  fun X ↦ rounded k (mixSystem k (H X) (C X) d)

noncomputable def relationCost (P J : Polynomial ℕ) :=
  let u : Polynomial ℕ := 2*(Polynomial.X+1)
  let l := u+u
  let a := l*(4*l+2)
  let t := l*(2*a)
  let b := P+a
  let z := l*(l*(J+(b+t)+1)+a)
  b + (size*size*(z+a)+t) + a + a

theorem relation_cost (hk : 1 ≤ k) (P J : Polynomial ℕ) :
    rowCost E₀ ww (J.eval k) (P.eval k + adder ww) + adder ww ≤ (relationCost P J).eval k := by
  have he : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  have ht : (relationCost P J).eval k = rowCost (N*N) ww (J.eval k)
      (P.eval k + adder ww) + adder ww := by
    simp only [relationCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
      Polynomial.eval_ofNat,size_eq,Polynomial.eval_X,rowCost,multiplyCost,scaleCost,adder,
      Disclosure.Selective.Counts.high_width k hk,scale]
  rw [ht]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ he) _) _) _) _

theorem row_parity (hk : 1 ≤ k) (P J : Polynomial ℕ)
    (c z : Batch k → Edge k → T) (y : Batch k → T)
    (hc : ∀ l, Has raw ww (fun X ↦ c X l) (J.eval k))
    (hz : ∀ l, Has raw ww (fun X ↦ z X l) (P.eval k + adder ww))
    (hy : Has raw ww y (P.eval k + adder ww)) :
    Eigen.Bit raw (fun X ↦ parityHom k hk (nearestDigit k (mixRow k (c X) (z X) (y X))))
      ((relationCost P J).eval k) :=
  Builds.budget (nearest_gates k hk _ _ (row_gates k c z y (J.eval k) (P.eval k + adder ww)
    hc hz hy)) (relation_cost k hk P J)

theorem builder_word (H : Builder k) (a : ℕ) (h : built k H a)
    (f : System k → T) (hf : Has (systemWires k) ww f 0) :
    Has raw ww (fun X ↦ f (H X)) a := by
  simpa only [add_zero,pull,Has,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,
    ← Set.range_comp,Function.comp_def] using! Builds.series h (hf.subst H)

theorem minus_const (f : Batch k → T) (a : ℕ) (hf : Has raw ww f a) (z : T) :
    Has raw ww (fun X ↦ f X - z) (a+adder ww) := by
  have hq : D*D = 2^ww := by rw [pow_add]; rfl
  simpa only [sub_eq_add_neg,add_zero] using! plus hq hf (constant (-z))

theorem mix_mask (hk : 1 ≤ k) (H : Builder k) (C : Mixer k) (P J : Polynomial ℕ)
    (h : built k H (P.eval k)) (hc : readyMix k C (J.eval k)) (j : Edge k) (i : Fin N) :
    Eigen.Bit raw (fun X ↦ parityHom k hk (nearestDigit k (mixMasks k (H X) (C X) j i)))
      ((relationCost P J).eval k) := by
  have hm (t : Edge k) : Has raw ww (fun X ↦ (H X t).1 i) (P.eval k + adder ww) :=
    (builder_word k H (P.eval k) h (fun Z₀ ↦ (Z₀ t).1 i) (system_mask k t i)).budget (Nat.le_add_right (P.eval k) (adder ww))
  exact row_parity k hk P J (fun X ↦ C X j) (fun X l ↦ (H X l).1 i)
    (fun X ↦ (H X j).1 i) (hc j) hm (hm j)

theorem mix_body (hk : 1 ≤ k) (H : Builder k) (C : Mixer k) (P J : Polynomial ℕ)
    (h : built k H (P.eval k)) (hc : readyMix k C (J.eval k)) (d : Labels k) (j : Edge k) :
    Eigen.Bit raw (fun X ↦ parityHom k hk (nearestDigit k (mixSystem k (H X) (C X) d j).2))
      ((relationCost P J).eval k) := by
  have hy (l : Edge k) : Has raw ww (fun X ↦ (H X l).2) (P.eval k) :=
    builder_word k H (P.eval k) h (fun Z₀ ↦ (Z₀ l).2) (system_body k l)
  exact row_parity k hk P J (fun X ↦ C X j) (fun X l ↦ (H X l).2 - embedDigit k (d l))
    (fun X ↦ (H X j).2) (hc j) (fun l ↦ minus_const k (fun X ↦ (H X l).2) (P.eval k) (hy l) (embedDigit k (d l)))
      ((hy j).budget (Nat.le_add_right (P.eval k) (adder ww)))

theorem mix_ready (hk : 1 ≤ k) (H : Builder k) (C : Mixer k) (P J : Polynomial ℕ)
    (h : built k H (P.eval k)) (hc : readyMix k C (J.eval k)) (d : Labels k) :
    parityReady k hk (mixProposal k H C d) ((relationCost P J).eval k) :=
  ⟨mix_mask k hk H C P J h hc,mix_body k hk H C P J h hc d⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
