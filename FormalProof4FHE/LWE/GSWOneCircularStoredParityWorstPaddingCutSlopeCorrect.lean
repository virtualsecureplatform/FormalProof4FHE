import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeSelect

/-! # Correctness of the public reconstruction outside the two exceptional events -/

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


noncomputable def reconstruct (m q : ℕ) (P : T → Prop) (X : Fin (m*q) → T)
    (F : T → Equation k) :=
  build k (gap k m q P X) (chosen k m q P X F) w

def fault (s : Secret k) (j : Edge k) (P : T → Prop) (c : T) (F : T → Equation k) (a : T) :=
  P a ∧ ¬fits k s j c a (rootFactor k) (F a)

theorem correct (hk : 1 ≤ k) (s : Secret k) (j : Edge k) (m q : ℕ)
    (hm : 1 ≤ m) (hc : w*(2*m*(rootFactor k+rootFactor k))+m ≤ tolerance k)
    (P : T → Prop) (X : Fin (m*q) → T) (c : T) (F : T → Equation k)
    (hn : ¬missing k m q P X)
    (hf : ¬wrongPoint k m q (fault k s j P c F) X) :
    (mag (residual k s (productBit k s j) (reconstruct k m q P X F))).natAbs ≤ tolerance k := by
  have ht (t : ℕ) (hu : t < w) :
      (1 ≤ gap k m q P X t ∧ gap k m q P X t ≤ m) ∧
      usable k s j (rootFactor k+rootFactor k) t (gap k m q P X t) (chosen k m q P X F t) := by
    obtain ⟨z,hz⟩ := winner k m q P X hn t hu
    obtain ⟨hg,hy⟩ := selected k m q P X F t z hz
    rw [hg,hy]
    obtain ⟨hab,ha,hb⟩ := hz.1
    have he (u : Fin m) (hp : P (point k t (X z.1) u.val)) :
        fits k s j c (point k t (X z.1) u.val) (rootFactor k) (F (point k t (X z.1) u.val)) := by
      by_contra hv
      exact hf ⟨⟨t,hu⟩,u,z.1,hp,hv⟩
    refine ⟨by omega,difference k s j c _ _ t _ _ _ (he _ ha) ?_⟩
    have hw : point k t (X z.1) z.2.1.val +
        ((stepWeight k t*(z.2.2.val-z.2.1.val) : ℕ):T) = point k t (X z.1) z.2.2.val := by
      unfold point
      rw [add_assoc,← Nat.cast_add,← Nat.left_distrib,Nat.add_sub_of_le hab.le]
    rw [hw]
    exact he _ hb
  exact (finish k hk s j _ _ _ _ hm (fun t hu ↦ (ht t hu).1) (fun t hu ↦ (ht t hu).2)).trans hc

end Mini.Remix.Roll.Wet.Public.Slope

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
