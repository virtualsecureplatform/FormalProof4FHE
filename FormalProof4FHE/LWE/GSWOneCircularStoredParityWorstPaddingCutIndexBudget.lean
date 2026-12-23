import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutIndexFit

/-! # Polynomial overhead and negligible advantage after reindexing -/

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

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {ℓ : ℕ}
local notation "ww" => ((width k - cutoff k)+(width k - cutoff k))
local notation "R" => ZMod (modulus ℓ)
local notation "M" => (count ℓ + count ℓ)
local notation "Big" => BatchTranscript R N M
local notation "Pads" => Masks (modulus ℓ) N M
local notation "Err" => Fin M → R
local notation "Places" => Edge k ↪ Fin M


theorem sub_negligible {f : ℕ → ℝ≥0∞} (hf : negligible f) :
    negligible (fun i ↦ f (subIndex i)) := by
  intro n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((hf (2*n)).comp sub_tends) (fun _ ↦ bot_le) ?_
  intro i
  simp only [Function.comp_apply,pow_mul]
  have h : i ≤ subIndex i ^ 2 := by have := sub_width_bound i; omega
  have he : (i : ℝ≥0∞) ≤ (subIndex i : ℝ≥0∞)^2 := by exact_mod_cast h
  gcongr

noncomputable def subBudget (J : Polynomial ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  (size.comp (X^2) + 1)*(rowPolynomial+rowPolynomial)*(X+1)^2*(X+1)^2+J.comp (X^2)

private theorem eval_le (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n x => simp only [Polynomial.eval_monomial]; gcongr

theorem sub_budget (J : Polynomial ℕ) :
    (N+1)*(count (subIndex k)+count (subIndex k))*width (subIndex k)*width (subIndex k) +
      J.eval k ≤ (subBudget J).eval (subIndex k) := by
  have h : k ≤ subIndex k ^ 2 := by have := sub_width_bound k; omega
  simp only [subBudget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,rowPolynomial_eval,width,scale]
  rw [← size_eq k]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (eval_le size h) _)))) (eval_le J h)

local notation "Ccost" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost
private theorem maxCross (dim : ℕ → ℕ) (b : ℕ) :
    ∃ G : Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Input dim k → Bool, Builds (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.inputs dim k) {G} b ∧
      ∀ H, Builds (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.inputs dim k) {H} b → Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost dim k H ≤ Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost dim k G := by
  let U := Finset.univ.filter (fun H ↦ Builds (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.inputs dim k) {H} b)
  have hn : U.Nonempty := by
    exact ⟨fun _ ↦ false,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Builds.constant _ false).budget (Nat.zero_le _)⟩⟩
  obtain ⟨g,hg,hm⟩ := Finset.exists_max_image U (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost dim k) hn
  exact ⟨g,(Finset.mem_filter.mp hg).2,fun f hf ↦ hm f
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)⟩



theorem cross_secure (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : (width i - cutoff i)+(width i - cutoff i) ≤ width (subIndex i))
        (r : Edge i ↪ Fin (count (subIndex i)+count (subIndex i))) (σ : Order (hiddenSize i) i)
        (F : Prediction.Bits (dimension i - hiddenSize i) → System i → Bool),
        (∀ b, Builds (systemWires i) {F b} (J.eval i)) →
        |cross_exteriorMean i hk r σ F - (𝔼 b, uniformMean i (F b))| ≤ ε i := by
  choose G hg hm using fun i ↦ maxCross i dimension ((subBudget J).eval i)
  refine ⟨fun i ↦ Ccost dimension (subIndex i) (G (subIndex i)),sub_negligible (hl _ G hg),?_⟩
  intro i hk r σ F hf
  obtain ⟨f,hf',ht⟩ := cross_reduce i hk r σ F J hf
  exact ht.trans (hm (subIndex i) f (hf'.budget (sub_budget i J)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
