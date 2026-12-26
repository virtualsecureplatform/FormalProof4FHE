import FormalProof4FHE.LWE.GSWOneCircularMaskOrbitCoins

/-! # Using one order for each set of row permutations -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskOrbit
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open LeftoverHash (binarySubsetSum)
open PermutationSpan (moves Code code_card orbit rankMean)
open NativeBias (correlated independentMean)
open WalshBand (contrast)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeDisclosure (restored)
open ProjectionCells (response)
open OrientationBudget (rounds ratio)
open NativeWindow (prepare sample post_score)
open HelperEntropy (padding exchange)
open NativeBias (coins pay takeRows)
open ProjectionSize (payoff simulate low)
open FormalProof4FHE.BlockBinary

/-! ## Coupling the orders of the projected matrix -/

section

variable {n b : ℕ} {X : Type} (L : Fin n → Fin b)
local notation "Rows" => Fin n → X

def group (T : Rows) := Set.range (fun e : moves L ↦ T ∘ e.val)

theorem contains (T : Rows) : T ∈ group L T := ⟨1,rfl⟩

theorem group_eq (T : Rows) (e : moves L) : group L (T ∘ e.val) = group L T := by
  ext U
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨e*p,rfl⟩
  rintro ⟨p,rfl⟩
  refine ⟨e⁻¹*p,?_⟩
  change T ∘ (e * (e⁻¹ * p)).val = _
  rw [mul_inv_cancel_left]

noncomputable def canonical (T : Rows) : Rows :=
  Classical.choose (show ∃ U, U ∈ group L T from ⟨_,contains L T⟩)

theorem canonical_eq (T : Rows) (e : moves L) :
    canonical L (T ∘ e.val) = canonical L T := by
  unfold canonical
  congr 1
  rw [group_eq]

theorem restore (T : Rows) : ∃ e : moves L, canonical L T ∘ e.val = T := by
  have ht : canonical L T ∈ group L T :=
    Classical.choose_spec (show ∃ U, U ∈ group L T from ⟨_,contains L T⟩)
  obtain ⟨p,hp⟩ := ht
  refine ⟨p⁻¹,?_⟩
  rw [← hp]
  change T ∘ (p*p⁻¹).val = _
  rw [mul_inv_cancel]
  rfl

noncomputable def index (T : Rows) := (restore L T).choose

theorem index_eq (T : Rows) : canonical L T ∘ (index L T).val = T := (restore L T).choose_spec

end

/-! ## Factoring the projected response through rearrangements of the actual masks -/

section

variable (k : ℕ) (d : ℕ → ℕ) {l : ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "idx" => atRoot k
local notation "D" => d (atRoot k)
local notation "R" => (count (atRoot k)+count (atRoot k))
local notation "V" => ZMod (modulus (atRoot k))
local notation "Q" => ZMod (modulus k)
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "scaleOK" => atRoot k ≤ k
local notation "Tmat" => Fin N → (im)
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "High" => Matrix (Fin N) (Fin M) V
local notation "Seeds" => Fin M → Bits D × (Fin R → V) × (Fin R → V)
local notation "Body" => Fin M → Q
local notation "coinLaw" => ProbComp.sampleIID (count k) (NativeBias.coins
  (d (atRoot k)) (count (atRoot k)+count (atRoot k)) (narrow (atRoot k)))
local notation "freshLaw" => ProbComp.sampleIID (count k) (fresh k)
local notation "labels" => Fin N → Fin l
local notation "Obs" => HelperEntropy.Observation k

open NativeBias (shortMask body)
open HelperEntropy (modulus_split)

def input (c : Low) (B : High) (y : Body) : Obs := (HelperEntropy.join (modulus k) c B,y)

/-- Keep c and y fixed. Apply the same permutation to the upper rows
of the public masks and the upper rows of all control masks. -/
noncomputable def table (L : labels) (F : Family) (c : Low) (B : High) (y : Body) :
    Matrix (moves L) Ks ℝ :=
  Matrix.of fun p ↦ pay k F (input k c (reorder p.val B) y)

noncomputable def coupled (hk : scaleOK) (L : labels) (F : Family) (c : Low) (x : Seeds)
    (e : Body) (T : Tmat) (z : im) :=
  table k L F c (shortMask (takeRows k) x (canonical L T)) (body (modulus_split k hk) x z + e)
    (index L T)

theorem coupled_eq (hk : scaleOK) (L : labels) (F : Family) (c : Low) (x : Seeds)
    (e : Body) (T : Tmat) (z : im) :
    coupled k d hk L F c x e T z = payoff k d hk F c
      (permSeeds ((index L T).val.viaFintypeEmbedding (takeRows k)) x) e T z := by
  have ht := lifted_eq (takeRows k) (modulus_split k hk) (index L T).val x
    (canonical L T) e z c
  rw [index_eq] at ht
  rw [payoff,simulate,ht]
  rfl

theorem mean_eq (hk : scaleOK) (L : labels) (F : Family) (c : Low)
    (T : Tmat) (z : im) (s : Ks) :
    (expectation (coinLaw) fun x ↦ expectation (freshLaw) fun e ↦ coupled k d hk L F c x e T z s) =
      expectation (coinLaw) fun x ↦ expectation (freshLaw) fun e ↦ payoff k d hk F c x e T z s := by
  simp only [coupled_eq]
  exact seeds_mean ((index L T).val.viaFintypeEmbedding (takeRows k)) (narrow idx)
    (fun x ↦ expectation (freshLaw) fun e ↦ payoff k d hk F c x e T z s)

theorem rank_le (hk : scaleOK) (L : labels) (F : Family) (c : Low) (x : Seeds)
    (e : Body) (T : Tmat) (z : im) :
    (orbit L (PermutationSpan.shifted (coupled k d hk L F c x e) 0) (T,z)).rank ≤
    (table k L F c (shortMask (takeRows k) x (canonical L T))
      (body (modulus_split k hk) x z + e)).rank := by
  let B := table k L F c (shortMask (takeRows k) x (canonical L T))
    (body (modulus_split k hk) x z + e)
  let f (p : moves L) := index L (T ∘ p.val)
  have he : orbit L (PermutationSpan.shifted (coupled k d hk L F c x e) 0) (T,z) =
      B.submatrix f id := by
    ext p s
    simp only [orbit,Matrix.of_apply,PermutationSpan.shifted,PermutationSpan.act,add_zero,
      coupled,canonical_eq,Matrix.submatrix_apply,id_eq,B,f]
  rw [he]
  exact B.rank_submatrix_le _ _

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskOrbit
