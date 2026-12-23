import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutIsolation

/-! # Column probes with an unchanged folded residual -/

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



def probeColumn (i : Fin N) : Coefficients k :=
  fun _ ↦ Pi.single i (embedDigit k 1)

def probeOffset (i : Fin N) (a : ℕ) : System k :=
  fun j ↦ ((a • probeColumn k i) j,embedDigit k a)

theorem probe_dot (i : Fin N) (a : ℕ) (s : Secret k) (j : Edge k) :
    dotProduct (binaryEmbed s) ((a • probeColumn k i) j) =
      if s i then embedDigit k a else 0 := by
  rw [Pi.smul_apply,dotProduct_smul]
  simp only [probeColumn,dotProduct_single,binaryEmbed]
  have he : embedDigit k a = a • embedDigit k 1 := by
    rw [← map_nsmul,nsmul_eq_mul,mul_one]
  split <;> simp [he]

theorem probe_true (i : Fin N) (a : ℕ) (A : Coefficients k) (s : Secret k)
    (e : NoiseT) (hs : s i = true) :
    addRows k (probeOffset k i a) (equations k A s e) =
      equations k (A + a • probeColumn k i) s e := by
  funext j
  simp only [addRows,probeOffset,equations,Pi.add_apply,dotProduct_add,probe_dot,hs,ite_true]
  exact Prod.ext rfl (by dsimp; abel)

theorem probe_residue (i : Fin N) (a : ℕ) (X : System k) (t : Secret k) (j : Edge k) :
    rowResidue k t j (addRows k (probeOffset k i a) X j) = rowResidue k t j (X j) := by
  have he : folded k (embedDigit k a) = 0 := by
    change lower k (embedDigit k a + embedDigit k a) = 0
    rw [map_add,lower_embed,zero_add]
  simp only [rowResidue,addRows,probeOffset,residual,dotProduct_add,probe_dot,map_sub,map_add,he]
  split <;> simp [he]

theorem probe_false (hk : 3 ≤ k) (i : Fin N) (a : ℕ) (ha : 0 < a)
    (hd : a < radixSize k) (b : ℕ) (hb : 2*b < radixSize k)
    (A : Coefficients k) (s : Secret k) (e : NoiseT)
    (he : ∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ b)
    (hs : s i = false) :
    ¬consistent k s (addRows k (probeOffset k i a) (equations k A s e)) b := by
  intro hc
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < E₀ from by have := edge_capacity k hk; omega)
  have ht := hc j
  have h : (a : ZMod (radixSize k)) = 0 := by
    apply separated_digit k b hb _ _ _ (he j)
    simp only [map_zero,sub_zero]
    simp only [addRows,probeOffset,equations,residual,dotProduct_add,probe_dot,hs,
      Bool.false_eq_true,ite_false,add_zero,add_assoc,add_sub_add_left_eq_sub,add_sub_cancel_left] at ht
    rwa [add_comm]
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hd,ZMod.val_zero] at this
  omega

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
