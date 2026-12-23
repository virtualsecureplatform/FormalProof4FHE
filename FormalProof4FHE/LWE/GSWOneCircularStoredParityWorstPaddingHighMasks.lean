import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingHigh

/-! # Uniform public masks and a fixed table of low digits -/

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

open Disclosure.Selective.Counts (up_down chunk_pos)

def joinDigits : (hi) × (low) ≃ src where
  toFun p j i := upWord k (p.1 j i) + (p.2 j i).val
  invFun A := (fun j i ↦ downWord k (A j i),
    fun j i ↦ ⟨(A j i).val % B,Nat.mod_lt _ (chunk_pos k)⟩)
  left_inv p := by
    apply Prod.ext
    · funext j i
      exact down_up_low k _ _ (p.2 j i).isLt
    funext j i
    apply Fin.ext
    let x := p.1 j i
    let a := p.2 j i
    have ht : B * x.val + a.val < modulus k := by
      rw [← radix_factor]
      exact lt_of_lt_of_le (Nat.add_lt_add_left a.isLt _) (by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ x.val_lt)
    change ((↑(B*x.val) + (a.val:R)) : R).val % B = a.val
    rw [← Nat.cast_add,ZMod.val_natCast_of_lt ht,add_comm,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt a.isLt]
  right_inv A := by
    funext j i
    exact (congrArg (· + ((↑((A j i).val % B)):R)) (up_down k (A j i))).trans
      (sub_add_cancel _ _)

theorem fix_digits (F : src → ℝ) :
    ∃ a : low, (𝔼 A : hi, F (joinDigits k (A,a))) ≤ 𝔼 X, F X := by
  have : Nonempty (low) := ⟨fun _ _ ↦ ⟨0,chunk_pos k⟩⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ
    (fun d : low ↦ 𝔼 A : hi, F (joinDigits k (A,d))) Finset.univ_nonempty
  refine ⟨a,(Finset.le_expect Finset.univ_nonempty ha).trans ?_⟩
  have h := Fintype.expect_equiv (joinDigits k) (fun p ↦ F (joinDigits k p)) F (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm] at h
  exact h.le

def raisePublic (a : low) (X : pub) : Public k :=
  (Matrix.of fun i j ↦ upWord k (X.1 i j) + (a j i).val, upWord k ∘ X.2)

def offset (a : low) (s : Secret k) (j : Fin r₀) : R :=
  ∑ i, binaryEmbed s i * ((a j i).val : R)

theorem offset_bound (a : low) (s : Secret k) (j : Fin r₀) :
    (LatticeCrypto.centeredRepr (offset k a s j)).natAbs ≤ N * B := by
  unfold offset
  refine (centeredRepr_finset_sum_natAbs_le _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin N, B) (Finset.sum_le_sum ?_) (by simp)
  intro i _
  simp only [binaryEmbed]
  split
  · rw [one_mul]
    exact (centeredRepr_natCast_natAbs_le _).trans (a j i).isLt.le
  rw [zero_mul]
  simpa using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans (Nat.zero_le B)

theorem raise_encode (a : low) (s : Secret k) (A : hi) (e : Fin r₀ → Z) :
    raisePublic k a (Recycle.encode (binaryEmbed s) A e) =
      Recycle.encode (binaryEmbed s) (joinDigits k (A,a))
        (fun j ↦ upWord k (e j) - offset k a s j) := by
  refine Prod.ext rfl ?_
  funext j
  change upWord k ((binaryEmbed s ᵥ* Recycle.rows A) j + e j) =
    (binaryEmbed s ᵥ* Recycle.rows (joinDigits k (A,a))) j + (upWord k (e j) - offset k a s j)
  have he : upWord k ((binaryEmbed s ᵥ* Recycle.rows A) j) =
      ∑ i, binaryEmbed s i * upWord k (A j i) := by
    simp only [vecMul,dotProduct,map_sum,binaryEmbed]
    apply Finset.sum_congr rfl
    intro i _
    change upWord k ((if s i then 1 else 0) * A j i) = _
    split <;> simp
  rw [map_add,he]
  change _ = (∑ i, binaryEmbed s i * (upWord k (A j i) + ((a j i).val:R))) + _
  simp only [mul_add,Finset.sum_add_distrib,offset]
  abel

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
