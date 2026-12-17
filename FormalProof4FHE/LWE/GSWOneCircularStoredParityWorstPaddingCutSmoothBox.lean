import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSmoothTranslate

/-! # A finite interval comparison for mask-dependent displacements -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

noncomputable def boxLaw (r : ℕ) : ProbComp (Fin E₀ → T) :=
  ProbComp.sampleIID E₀ (UniformInterval.draw (D*D) r)

noncomputable def unpackBox (x : BoxVec) : NoiseT := fun j ↦ x (Fintype.equivFin (Edge k) j)

def inBox (r : ℕ) (e : NoiseT) := ∀ j, (mag (e j)).natAbs ≤ r

theorem unpack_in_box (r : ℕ) (x : BoxVec) (hx : x ∈ support (boxLaw k r)) :
    inBox k r (unpackBox k x) := by
  intro j
  have hh := TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply E₀
    (fun _ ↦ UniformInterval.draw (D*D) r) x hx (Fintype.equivFin (Edge k) j)
  obtain ⟨t,_,ht⟩ := mem_support_map_peel (UniformInterval.value (D*D) r)
    ($ᵗ Fin (2*r+1)) hh
  rw [unpackBox,ht]
  exact UniformInterval.value_centered_bound _ _ _

theorem box_slice (r b : ℕ) (e z : NoiseT) (he : inBox k (narrowPrecision k) e)
    (hz : inBox k b z) (F : (NoiseT) → ℝ) (hf : ∀ x, 0 ≤ F x) :
    Disclosure.Selective.Counts.share E₀ r (narrowPrecision k + b) *
        expectation (boxLaw k r) (fun x ↦ F (z + unpackBox k x)) ≤
      expectation (boxLaw k (r+(narrowPrecision k+b))) (fun x ↦ F (e + unpackBox k x)) := by
  let v := Fintype.equivFin (Edge k)
  let a : BoxVec := fun i ↦ e (v.symm i) - z (v.symm i)
  have ha (i) : (mag (a i)).natAbs ≤ narrowPrecision k + b :=
    (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (he _) (hz _))
  have h := ticket_embed r _ a ha (fun x ↦ F (z + unpackBox k x)) (fun _ ↦ hf _)
  have eq (x : BoxVec) : z + unpackBox k (a+x) = e + unpackBox k x := by
    funext j
    simp only [Pi.add_apply,unpackBox,a,v,Equiv.symm_apply_apply]
    abel
  simpa only [eq,boxLaw] using h

theorem box_share (r B : ℕ) (h : 2*E₀*B ≤ r) :
    1 ≤ 2 * Disclosure.Selective.Counts.share E₀ r B := by
  have hs := share_lower E₀ r B
  have ht : 2 * (E₀:ℝ) * ((B:ℝ) / (2*r+1)) ≤ 1/2 := by
    rw [← mul_div_assoc]
    have hh : 2*(E₀:ℝ)*B ≤ r := by exact_mod_cast h
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
