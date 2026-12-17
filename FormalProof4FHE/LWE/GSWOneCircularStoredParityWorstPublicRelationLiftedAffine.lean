import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedGame

/-! # Binary LWE hardness for affine plantings in the same matrix shape -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

open Sum (inl inr)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has BatchSize)
open IntervalCover.Circuit.Gates.Validation (residue residueCost)
open GSWQuadraticPreimageGSW
local notation "W" => width k
local notation "Q" => StoredParity.signal (native k) pub
local notation "col" => Fin.natAdd (publicSamples k)

open Correction.Affine (applyShift response uniform_affine)
open Correction.Affine.Rigidity.Public (swap)

def shiftedTable (h : Secret k → Body k) (x : Sample k) :=
  table k (x.2 + (0,h x.1))

noncomputable def attempt (G : Algorithm k) (h : Secret k → Body k) :=
  expectation (source k) fun x ↦
    let T := shiftedTable k h x
    if validVec k T (G T) then (1:ℝ) else 0

theorem genuine (G : Algorithm k) :
    success k G = attempt k G (fun s ↦ gadgetBlock k *ᵥ product k s) := by
  rw [success,distribution,expectation_map,expectation_congr_evalDist (real_normalized _ _ _ _)]
  simp only [attempt,shiftedTable,source,Pair.instanceDraw,Span.bind_E,
    fixedRealView,GSWBinaryRandomization.realView,expectation_pure,encode,raw,
    readView_storeTranscript,signal_product,Prod.mk_add_mk,add_zero]
  simp_rw [add_right_comm (vecMul _ _) _ (StoredParity.signal _ _ _)]
  rfl

theorem pay_at (hk : 3 ≤ k) (G : Algorithm k) (s : Secret k) (A : Mask k)
    (e : Body k) (b : Body k) :
    let X : Batch k := (A,binaryEmbed s ᵥ* A + e + b)
    let T := table k X
    (if validVec k T (G T) then (1:ℝ) else 0) ≤
      (if decode k (unsigned k G (save X)) = s then (1:ℝ) else 0) +
      charge k (e+b-Q s) A := by
  intro X T
  have hx : keyData k s A (e+b-Q s) = X := by
    refine Prod.ext rfl ?_
    change binaryEmbed s ᵥ* A + Q s + (e+b-Q s) = binaryEmbed s ᵥ* A + e + b
    abel
  have hd : decode k (unsigned k G (save X)) = decode k (pair k (G T)) := by
    have ht : encode k (save X) = T := by simp only [encode,raw,readView_storeTranscript]; rfl
    funext i
    apply Bool.eq_iff_iff.mpr
    change decide (G (encode k (save X)) (inr (inl i)) ≠ 0) = true ↔
      decide (-G T (inr (inl i)) ≠ 0) = true
    rw [ht,decide_eq_true_eq,decide_eq_true_eq,neg_ne_zero]
  rw [hd]
  refine le_trans ?_ (pay k s A (e+b-Q s) (pair k (G T)))
  rw [hx]
  split
  next h => rw [ite_eq_left (project k hk X _ h)]
  split <;> norm_num

theorem transfer (hk : 3 ≤ k) (G : Algorithm k) (z : Batch k) :
    attempt k G (fun s ↦ (applyShift k z s).2) ≤
      (expectation (source k) (fun x ↦ response k (decode k ∘ unsigned k G) x z)) +
        (1/2:ℝ)^k := by
  simp only [attempt,source,Pair.instanceDraw,Span.bind_E,expectation_pure]
  conv_rhs => rhs; rw [← expectation_const ($ᵗ Secret k) ((1/2:ℝ)^k)]
  rw [← expectation_add]
  apply Span.mono_E
  intro s
  rw [swap,swap ($ᵗ Mask k)]
  conv_rhs => rhs; rw [← expectation_const (ProbComp.sampleIID M (fresh k)) ((1/2:ℝ)^k)]
  rw [← expectation_add]
  apply Span.mono_E
  intro e
  let b := (applyShift k z s).2
  have hb : expectation ($ᵗ Mask k) (charge k (e+b-Q s)) ≤ (1/2:ℝ)^k := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    exact charge_bound k hk _
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [← expectation_add]
  apply Span.mono_E
  intro A
  simpa only [response,reward,Function.comp_apply,shiftedTable,applyShift,Prod.mk_add_mk,
    add_zero,b] using! pay_at k hk G s A e b

theorem affine_bound (hl : Hard dimension) (B : Polynomial ℕ) (G : ∀ j, Algorithm j)
    (hg : ∀ j, FitsAll j (G j) (B.eval j)) :
    ∃ ε : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (ε j)) ∧
      ∀ j, 3 ≤ j → ∀ z : Batch j, attempt j (G j) (fun s ↦ (applyShift j z s).2) ≤ ε j := by
  let w : Polynomial ℕ := (Polynomial.X + 1)^2
  have hw (j : ℕ) : w.eval j = width j := by
    simp only [w,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    rfl
  have hf : ∀ j, Fits j (decode j ∘ unsigned j (G j))
      ((B + w + (B + w) + 1 + 1 + 0 + 1).eval j) := by
    intro j
    simp only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_zero,hw]
    exact decode_small j _ (small_unsigned j _ (hg j))
  obtain ⟨ε,he,hu⟩ := uniform_affine (fun j ↦ decode j ∘ unsigned j (G j)) hl
    (P := B + w + (B + w) + 1 + 1 + 0 + 1) hf
  exact ⟨fun j ↦ ε j + (1/2:ℝ)^j,negligible_ofReal_add he DiscreteGaussianTail.half_pow_negligible,
    fun j hj z ↦ (transfer j hj _ z).trans (add_le_add (hu j z) le_rfl)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
