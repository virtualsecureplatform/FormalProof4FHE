import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstInternal

/-! # A simultaneous separation on every face of the secret cube -/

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

variable {r : ℕ → ℕ} (e : LayoutAt r k)
local notation "Ext" => Masks (modulus k) (dimension k - r k) M
local notation "L" => HalfAt r k

theorem affine_response (z : Batch k) (t : L) (s : Bits (r k)) :
    response k f e z t s = response k f e z (0,Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP t s) s := by
  have h := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.normalize
    g PP (validator k f) e (fresh k) z t s
  unfold sensitivity at h
  unfold response
  linarith only [h]

open Filter
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled eventually_small)

def Faces (r : ℕ → ℕ) (Q : Polynomial ℕ) : Prop :=
  ∃ (P : Polynomial ℕ) (F : ∀ j, Guess j) (d : ℕ),
    (∀ j, Fits j (F j) (P.eval j)) ∧
    ∃ᶠ j : ℕ in atTop, ∀ (E : LayoutAt r j) (b : Bits (dimension j - r j)),
      ∃ B : Masks (modulus j) (dimension j - r j) (count j),
        ∀ (t : Fin (Q.eval j) → HalfAt r j) (pick : Bits (r j) → Fin (Q.eval j)),
        1 < ((j:ℝ)+1)^d * ((𝔼 s, faceValue j (F j) E b B s) -
          𝔼 s, response j (F j) E (exterior (native j) (publicSamples j) E b B)
            (0,Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase (native j) (publicSamples j) (t (pick s)) s) s)

attribute [local irreducible] score in
theorem faces_of_failure (hl : Hard r) (Q : Polynomial ℕ) (hc : ¬OneWay) : Faces r Q := by
  obtain ⟨P,F,d,hf,hu⟩ := universal_of_failure hc
  obtain ⟨δ,hd,hm⟩ := menu_small P Q hl
  have he := eventually_small (scaled (2*(Polynomial.X+1)^d) hd)
  refine ⟨P,F,d+1,hf,?_⟩
  apply (hu.and_eventually ((eventually_ge_atTop 2).and he)).mono
  rintro j ⟨hj,hk,hs⟩ E b
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one] at hs
  let w := ((j:ℝ)+1)^d
  have hw : 0 < w := by unfold w; positivity
  have ha (t) : 1 / w ≤ score j (F j) t := by
    rw [div_le_iff₀ hw,mul_comm]
    exact (hj t).le
  obtain ⟨B,hB⟩ := best_exterior j (F j) E b ha
  refine ⟨B,?_⟩
  intro t pick
  simp_rw [← affine_response]
  have ht := hm j hk (F j) (hf j) E (exterior (native j) (publicSamples j) E b B) t pick
  rw [pow_succ,mul_comm (((j:ℝ)+1)^d),mul_assoc]
  have hh := mul_le_mul_of_nonneg_left (sub_le_sub hB ht) hw.le
  rw [mul_sub,mul_div_cancel₀ _ hw.ne'] at hh
  change 2 * w * δ j < 1 at hs
  have h2 : (2:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast (show 2 ≤ j+1 by omega)
  exact lt_of_lt_of_le (show (1:ℝ) < 2 * (1 - w*δ j) by linarith)
    (mul_le_mul h2 hh (by linarith) (by positivity))

theorem faces_of_circular_failure (hr : ∀ j, r j ≤ dimension j) (hl : Hard r)
    (Q : Polynomial ℕ) (hc : ¬Circular) : Faces r Q :=
  faces_of_failure hl Q ((circular_iff_oneWay
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension hr hl)).not.mp hc)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
