import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFace

/-! # Exact fresh-key disintegration on every secret face -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWBinaryRandomization (transformTranscript)
open Correction.Affine (Secret)
open scoped Classical


open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction
open Correction.Affine (Body)
open Correction.Affine.Rigidity.Public (verify)
open IntervalCover.Circuit.Gates.Validation (checkPoly check_eval deterministic)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (point_mix)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)


local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)
noncomputable def acceptsAt (s : Secret k) :=
  Extrapolate.score (fixedKey (fresh k) s) (liftObserver g N PP (validator k f))

theorem score_le_accepts (s : Secret k) : score k f s ≤ acceptsAt k f s := by
  rw [score,chance,← RandomCheck.indicator,expectation_map,acceptsAt,Extrapolate.score,
    PartialSearch.event]
  unfold expectation
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ support (fixedKey (fresh k) s)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    by_cases h : f (save x) = s
    · simp only [liftObserver,validator,verify,readView_storeTranscript,h,valid k s x hx]
      simp
    dsimp only
    rw [ite_eq_right h]
    exact ENNReal.toReal_nonneg
  simp [probOutput_eq_zero_of_not_mem_support hx]

variable {r : ℕ → ℕ} (e : LayoutAt r k) (b : Bits (dimension k - r k))
local notation "Ext" => Masks (modulus k) (dimension k - r k) M

def internal (s : Bits (r k)) : HalfAt r k := (0,Layout.cross g N PP (hidden e s))

noncomputable def faceValue (B : Ext) (s : Bits (r k)) :=
  response k f e (exterior g PP e b B) (internal k e s) s

set_option maxHeartbeats 800000 in
theorem face_law (s : Bits (r k)) (D : ViewObserver k) :
    Extrapolate.score (fixedKey (fresh k) (Restriction.join e Bool (s,b))) (liftObserver g N PP D) =
      𝔼 B : Ext, Extrapolate.score (Twin.fixed (fresh k) M s)
        (onHalf g PP D e (pad e (internal k e s) + exterior g PP e b B)) := by
  let E := (masks (q := modulus k) (m := M) e).trans
    (Equiv.subRight (Restriction.shift e g PP b))
  unfold Extrapolate.score
  rw [← StoredParity.average]
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  simp only [fixedRealView,GSWBinaryRandomization.realView,Twin.fixed,bind_assoc,pure_bind]
  conv_lhs => rw [← split_draw E,evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun u ↦ ?_
  simp only [onHalf,Tangent.Clique.Direct.Reorder.Block.Fixed.shifted,← add_assoc,← pad_sum]
  rw [exterior_eq]
  have he : ((A,vecMul (binaryEmbed s) A + u) : HalfAt r k) + internal k e s =
      (A,vecMul (binaryEmbed s) A + Layout.cross g N PP (hidden e s) + u) :=
    Prod.ext (add_zero _) (add_right_comm _ _ _)
  rw [he,extend_eq]
  rw [sub_add_cancel,add_assoc (vecMul _ (_ - _)) (vecMul _ _) _,← Layout.signal_eq]
  rfl

theorem full_face (s : Bits (r k)) :
    acceptsAt k f (Restriction.join e Bool (s,b)) = 𝔼 B, faceValue k f e b B s :=
  face_law k e b s (validator k f)

theorem best_exterior {c : ℝ}
    (h : ∀ t, c ≤ score k f t) :
    ∃ B : Ext, c ≤ 𝔼 s, faceValue k f e b B s := by
  obtain ⟨B,_,hb⟩ := Finset.exists_max_image Finset.univ
    (fun B ↦ 𝔼 s, faceValue k f e b B s) Finset.univ_nonempty
  refine ⟨B,le_trans ?_ (Finset.expect_le Finset.univ_nonempty hb)⟩
  rw [Finset.expect_comm]
  apply Finset.le_expect Finset.univ_nonempty
  intro s _
  rw [← full_face]
  exact (h _).trans (score_le_accepts k f _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
