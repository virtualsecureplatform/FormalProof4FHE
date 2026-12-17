import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixPublicDigits

/-! # Uniform matrix embedding into the genuine public mask prefix -/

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
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim
open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public (swap)
open GSWMixedStoredView TFHE.NoiseBounds
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash

variable (f : Guess k) (s : Secret k) (A : Table k) (b : Body k) (W : Columns k)
variable (P : Polynomial ℕ)

def plant : Table k :=
  Matrix.of fun i j ↦ if h : j.val < depth k then W (.inr (.inl i)) ⟨j.val,h⟩ else A i j

def unplant : Columns k :=
  Sum.elim (fun i ↦ W (.inl i)) (Sum.elim
    (fun i j ↦ A i (slot k j)) (fun i ↦ W (.inr (.inr i))))

def plantSwap : Equiv.Perm (Table k × Columns k) :=
  let g := fun p : Table k × Columns k ↦ (plant k p.1 p.2,unplant k p.1 p.2)
  have hi : Function.Involutive g := by
    rintro ⟨X,B⟩
    apply Prod.ext
    · ext i j
      by_cases h : j.val < depth k <;> simp [g,plant,unplant,slot,h]
    funext i j
    rcases i with _|a|c <;> simp [g,plant,unplant,slot]
  ⟨g,g,hi,hi⟩

theorem plant_mean (g : Table k → ℝ) :
    expectation ($ᵗ AType) g = expectation ($ᵗ AType) fun X ↦
      expectation ($ᵗ Columns k) fun B ↦ g (plant k X B) := by
  have h := Fintype.expect_equiv (plantSwap k) (fun p ↦ g (plant k p.1 p.2))
    (fun p ↦ g p.1) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at h
  simp only [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  simpa using h.symm

def onActual := f (save (A,actual k s A b))
def onPlant := onActual k f s (plant k A W) b

theorem planted_near (hk : 2 * checkRadius k ≤ Approx.tolerance k)
    (he : b ∈ support err) (t : Secret k) (hn : t ≠ s)
    (ht : passes k (plant k A W) (actual k s (plant k A W) b) t) :
    Approx.near k W (pad k (delta k s t)) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    have h₀ : delta k s t = 0 := funext fun i ↦ congrFun h (.inr (.inl i))
    exact hn (delta_injective k s (by simp [delta] at h₀ ⊢; exact h₀))
  · have hu : (LatticeCrypto.centeredRepr (1:R)).natAbs ≤ wideRadius k := by
      have hb := centeredRepr_natCast_natAbs_le (q := modulus k) 1
      rw [Nat.cast_one] at hb
      exact hb.trans (Nat.succ_le_of_lt (by unfold wideRadius GSWOneCircular.weight radius; positivity))
    have hz : (LatticeCrypto.centeredRepr (0:R)).natAbs ≤ wideRadius k := by
      simpa using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
        (Nat.zero_le (wideRadius k))
    rintro (_|i|j)
    · exact hz
    · cases hf : s i <;> cases hg : t i <;>
        simp [pad,delta,binaryEmbed,hf,hg,hu,hz,LatticeCrypto.centeredRepr_natAbs_neg]
    exact hz
  intro j
  have hj := (false_bound k s (plant k A W) b he t ht j).trans hk
  simpa [mulVec,vecMul,dotProduct,asMatrix,pad,Fintype.sum_sum_type,plant,slot,
    j.isLt,mul_comm] using hj

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
