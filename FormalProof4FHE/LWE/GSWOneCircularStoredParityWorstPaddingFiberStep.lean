import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingFiber

/-! # A short balanced relation remains balanced after restricting one bit -/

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

variable {I : Type} [Fintype I] (a : I → Secret k)

theorem digit_equal (x y : ℕ) (hx : x < D) (hy : y < D)
    (he : (mag (embedDigit k x - embedDigit k y)).natAbs < D) : x = y := by
  rw [← map_sub,embed_norm] at he
  have hz : (mag ((x:Z) - (y:Z))).natAbs = 0 := by
    by_contra h
    exact he.not_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h))
  rw [LatticeCrypto.centeredRepr_eq_valMinAbs,Int.natAbs_eq_zero] at hz
  have hxy : (x:Z) = (y:Z) := sub_eq_zero.mp (by
    rw [← ZMod.coe_valMinAbs ((x:Z) - (y:Z)),hz,Int.cast_zero])
  simpa only [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] using congrArg ZMod.val hxy

variable (X : System k) (b : ℕ) (h : ∀ t, consistent k (a t) X b)
include h

theorem balanced_pair (u v : I → ℕ) (hbal : balanced k a u v)
    (ht : tally u < D) (hb : 2 * (tally u * b) < D) (p : Edge k) :
    tally (keep k a (keep k a u p.val.1) p.val.2) =
      tally (keep k a (keep k a v p.val.1) p.val.2) := by
  have eq : noiseSum k a X u p +
      embedDigit k (↑(tally (keep k a (keep k a u p.val.1) p.val.2))) =
      noiseSum k a X v p +
      embedDigit k (↑(tally (keep k a (keep k a v p.val.1) p.val.2))) := by
    rw [← affine_split,← affine_split,affine_sum k a u (X p),affine_sum k a v (X p)]
    simp only [hbal.1,hbal.2]
  apply digit_equal k
  · exact lt_of_le_of_lt ((keep_le k a _ _).trans (keep_le k a _ _)) ht
  · exact lt_of_le_of_lt ((keep_le k a _ _).trans (keep_le k a _ _)) (hbal.1 ▸ ht)
  rw [show embedDigit k (↑(tally (keep k a (keep k a u p.val.1) p.val.2))) -
      embedDigit k (↑(tally (keep k a (keep k a v p.val.1) p.val.2))) =
      noiseSum k a X v p - noiseSum k a X u p by
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm,eq])]
  refine lt_of_le_of_lt ((centeredRepr_sub_natAbs_le _ _).trans
    (Nat.add_le_add (noiseSum_bound k a X b h v p) (noiseSum_bound k a X b h u p))) ?_
  rw [← hbal.1,← two_mul]
  exact hb

theorem balanced_keep (u v : I → ℕ) (hbal : balanced k a u v)
    (ht : tally u < D) (hb : 2 * (tally u * b) < D) (i : Fin N) :
    balanced k a (keep k a u i) (keep k a v i) := by
  refine ⟨hbal.2 i,fun j ↦ ?_⟩
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact balanced_pair k a X b h u v hbal ht hb ⟨(i,j),hij⟩
  · have hh (r : I → ℕ) : keep k a (keep k a r i) i = keep k a r i := by
      funext t
      cases hbit : a t i <;> simp [keep,hbit]
    rw [hh,hh,hbal.2]
  have hh (r : I → ℕ) : keep k a (keep k a r i) j = keep k a (keep k a r j) i := by
    funext t
    unfold keep
    split_ifs <;> rfl
  rw [hh,hh v]
  exact balanced_pair k a X b h u v hbal ht hb ⟨(j,i),hji⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
