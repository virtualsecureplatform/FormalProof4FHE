import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMiniPack

/-! # Uniform search bound under the smaller parameter -/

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

variable {l : ℕ}
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "SmallT" => (Fin (dimension l) → T) × T

theorem index_negligible {f : ℕ → ℝ≥0∞} (hf : negligible f) :
    negligible (fun i ↦ f (indexAt i)) := by
  intro n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((hf (2*n)).comp index_tends) (fun _ ↦ bot_le) ?_
  intro i
  simp only [Function.comp_apply,pow_mul]
  have h : i ≤ indexAt i ^ 2 := by have := index_square i; omega
  have he : (i : ℝ≥0∞) ≤ (indexAt i : ℝ≥0∞)^2 := by exact_mod_cast h
  gcongr

private theorem eval_le (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n x => simp only [Polynomial.eval_monomial]; gcongr


theorem smaller_search (hl : Hard dimension) (L : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i (g : Batch (indexAt i) → Secret (indexAt i)), efficient (indexAt i) g (L.eval i) →
        ordinary (indexAt i) g ≤ δ i := by
  let B := L.comp (Polynomial.X^2)
  choose G hg hm using fun i ↦ best_ordinary i (B.eval i)
  refine ⟨_,index_negligible (ordinary_secure hl B G hg),?_⟩
  intro i g h
  apply hm _ g
  intro j
  apply (h j).budget
  simp only [B,Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X]
  exact eval_le L (by have := index_square i; omega)

end Mini

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
