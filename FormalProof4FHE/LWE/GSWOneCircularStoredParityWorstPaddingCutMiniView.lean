import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMiniUniform

/-! # Only products inside the smaller secret need to be supplied -/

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
namespace Mini

variable {l m : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "SmallT" => (Fin (dimension l) → T) × T


def live (l : ℕ) (j : Edge k) := j.val.2.val < dimension l

noncomputable def trimRows (l : ℕ) (X : System k) : System k :=
  fun j ↦ if live k l j then X j else 0

def covers (h : LayoutFit k l m) (s : Secret l) (X : System k) (b : ℕ) :=
  ∀ j, live k l j →
    (mag (residual k (liftBits k h s) (productBit k (liftBits k h s) j) (X j))).natAbs ≤ b

theorem trim_consistent (h : LayoutFit k l m) (s : Secret l) (X : System k) (b : ℕ)
    (hx : covers k h s X b) :
    consistent k (liftBits k h s) (trimRows k l X) b := by
  intro j
  by_cases hj : live k l j
  · rw [trimRows,ite_eq_left hj]
    exact hx j hj
  have hs : liftBits k h s j.val.2 = false := by
    unfold liftBits
    rw [dite_eq_right (show ¬j.val.2.val < n from hj)]
  have hp : productBit k (liftBits k h s) j = 0 := by
    simp [productBit,binaryEmbed,hs]
  have hz : (mag (0:T)).natAbs ≤ b := by
    simpa using (centeredRepr_natCast_natAbs_le (q := D*D) 0).trans (Nat.zero_le b)
  simpa [trimRows,hj,residual,hp] using hz

noncomputable def feed (h : Fit k l) (C : Tbl) (F : Batch l → System k) (X : Batch l) :
    ShortInput k := (publicView k h C X,topBatch k (trimRows k l (F X)))

noncomputable def recover (h : Fit k l) (C : Tbl) (F : Batch l → System k)
    (g : ShortSolver k) (X : Batch l) : Secret l :=
  fun i ↦ g (feed k h C F X) (Fin.castLE h.cols i)

theorem recover_eq (h : Fit k l) (C : Tbl) (F : Batch l → System k) (g : ShortSolver k)
    (b t : ℕ) (hb : b+N+1 ≤ t) (he : narrowPrecision l ≤ t)
    (s : Secret l) (A : Pad l) (e : Fin (count l) → R)
    (hx : e ∈ support (ProbComp.sampleIID (count l) (narrow l)))
    (hg : succeeds k g t (masks k h C A))
    (hf : covers k h s (F (A,binaryEmbed s ᵥ* A + e)) b) :
    recover k h C F g (A,binaryEmbed s ᵥ* A + e) = s := by
  have hz : g (feed k h C F (A,binaryEmbed s ᵥ* A + e)) = liftBits k h s := by
    rw [feed,public_real]
    apply hg
    · intro j
      exact (public_noise k h _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply
        _ _ e hx (Fin.castLE h.rows j))).trans he
    intro j
    exact (top_valid k _ _ b (trim_consistent k h s _ b hf) j).trans hb
  funext i
  rw [recover,hz,lift_at]

end Mini

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
