import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixLeadingGame

/-! # Extracting two distinct guesses by fixing independent proposal coins -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (f : Guess k)

open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim

variable (G : Response k)

variable (s : Secret k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active (ones ceiling concentration)
variable (C : Seed k)

open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (Q : Polynomial ℕ)
local notation "factor" => (((Q.eval k : ℕ) : ℝ) + 1)

variable {l : ℕ} (tag : Secret k → Fin l → Bool) (m : ℕ)
variable (A : Table k) (b : Record k → Body k)

open Correction.Affine.Rigidity.Public.Rows (witness index)
open Correction.Affine.Rigidity.Public.Rows.Projection
open TFHE.NoiseBounds
variable (H : Matrix (Fin (size k)) (Fin (count k)) (ZMod (modulus k))) (E : Table k)
local notation "Y₀" => (embedRows k C * H + E)

variable (J : HSeed k) (y : Body k)


variable (W : Columns k)

open IntervalCover.Circuit.Gates.Elimination
open Correction.Affine.Rigidity.Public.Rows (Coords)
open LeftoverHash
variable (T : Columns k → Secret k) (P : Polynomial ℕ)
variable (U : Columns k → Secret k)


variable {I : Type} [Fintype I] (G₀ : I → Columns k → Secret k)

/-- The group and its mass can depend on the external matrix.
No group membership test is needed by the two output circuits. -/
def dispersed (p : ℝ) : Prop :=
  0 ≤ p ∧ ∃ V : Finset (Secret k),
    (∀ x ∈ V, ∀ y ∈ V, x ≠ y → nearHit k y A W x) ∧
    ∀ u : Secret k, p ≤ 𝔼 i, if G₀ i W ∈ V ∧ G₀ i W ≠ u then (1:ℝ) else 0

theorem dispersed_of_shared (hk : 11 ≤ k) (he : E ∈ support Z)
    (h : shared k f s C Q (highBits k Y₀ W) m Y₀ b)
    (p : ℝ) (hp : 0 ≤ p)
    (hm : ∀ u : Secret k, p ≤ 𝔼 i, if G₀ i W ∈ peers k f s C Q (highBits k Y₀ W) Y₀ b ∧
      G₀ i W ≠ u then (1:ℝ) else 0) :
    dispersed k Y₀ W G₀ p :=
  ⟨hp,(peers k f s C Q (highBits k Y₀ W) Y₀ b),
    fun x hx y hy ↦ high_pair k f s C Q m b H E W hk he h x y hx hy,hm⟩

theorem dispersed_square (p : ℝ) (h : dispersed k A W G₀ p) :
    p^2 ≤ 𝔼 i, 𝔼 j, if nearHit k (G₀ j W) A W (G₀ i W) then (1:ℝ) else 0 := by
  obtain ⟨hs,V,hu,hm⟩ := h
  have ha : p ≤ 𝔼 i, if G₀ i W ∈ V then (1:ℝ) else 0 := by
    refine (hm (fun _ ↦ false)).trans (Finset.expect_le_expect fun i _ ↦ ?_)
    split_ifs <;> first | norm_num; done | tauto
  rw [sq]
  refine (mul_le_mul_of_nonneg_left ha hs).trans ?_
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun i _ ↦ ?_
  split
  next hi =>
    rw [mul_one]
    refine (hm (G₀ i W)).trans (Finset.expect_le_expect fun j _ ↦ ?_)
    split
    next hj =>
      rw [ite_eq_left (hu _ hi _ hj.1 (Ne.symm hj.2))]
    split <;> norm_num
  rw [mul_zero]
  exact Finset.expect_nonneg fun _ _ ↦ by split <;> norm_num

theorem dispersed_bound (p : Columns k → ℝ) (h : ∀ V, dispersed k A V G₀ (p V)) :
    (expectation ($ᵗ Columns k) p)^2 ≤ 𝔼 i, 𝔼 j, twoRate k A (G₀ i) (G₀ j) := by
  have hb := SearchFiber.cauchy ($ᵗ Columns k) p (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (fun _ h0 ↦ absurd h0 one_ne_zero)
  simp only [expectation_const,div_one,one_mul] at hb
  refine hb.trans ?_
  simp only [twoRate,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  conv_rhs =>
    rw [Finset.expect_comm]
    arg 2
    ext
    rw [Finset.expect_comm]
  rw [Finset.expect_comm (f := fun j C ↦ 𝔼 i, if nearHit k (G₀ j C) A C (G₀ i C) then (1:ℝ) else 0)]
  refine Finset.expect_le_expect fun C _ ↦ ?_
  rw [Finset.expect_comm]
  exact dispersed_square k A C G₀ _ (h C)


theorem dispersed_secure (hl : Hard depth) (X : ∀ j, Table j)
    {J₀ : ℕ → Type} [∀ j, Fintype (J₀ j)] [∀ j, Nonempty (J₀ j)]
    (F : ∀ j, J₀ j → Columns j → Secret j)
    (hf : ∀ j i, finderFits j (F j i) (P.eval j))
    (p : ∀ j, Columns j → ℝ) (h : ∀ j V, dispersed j (X j) V (F j) (p j V)) :
    negligible (fun j ↦ ENNReal.ofReal (expectation ($ᵗ Columns j) (p j))) := by
  choose z _ hz using fun j ↦ Finset.exists_max_image Finset.univ
    (fun a : J₀ j × J₀ j ↦ twoRate j (X j) (F j a.1) (F j a.2)) Finset.univ_nonempty
  refine SearchFiber.decay_of_square _ ?_ (negligible_of_le ?_
    (two_secure P hl X _ _ (fun j ↦ hf j (z j).1) (fun j ↦ hf j (z j).2)))
  · intro j
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    exact Finset.expect_nonneg fun V _ ↦ (h j V).1
  intro j
  apply ENNReal.ofReal_le_ofReal
  refine (dispersed_bound j _ _ _ (h j)).trans ?_
  refine Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_
  exact Finset.expect_le Finset.univ_nonempty fun l _ ↦ hz j (i,l) (Finset.mem_univ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
