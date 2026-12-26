import FormalProof4FHE.LWE.GSWOneCircularNativeSpanApproximation

/-! # Response spaces and their orthogonal projections -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open HelperEntropy

open NativeHints

open NativeAux

open scoped InnerProductSpace
variable {X I : Type} [Fintype X] [Fintype I]

noncomputable def gram (e : I → X → ℝ) (x y : X) := ∑ i, e i x * e i y

theorem gram_apply (e : I → X → ℝ) (f : X → ℝ) (x : X) :
    applyRow (gram e) x f = ∑ i, (∑ y, f y * e i y) * e i x := by
  simp only [applyRow,gram,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem gram_mass [DecidableEq I] (e : I → X → ℝ)
    (h : ∀ i j, (∑ y, e j y * e i y) = if i = j then 1 else 0) :
    mass (gram e) = Fintype.card I := by
  have hu (x : X) (j : I) : applyRow (gram e) x (e j) = e j x := by
    simp [gram_apply,h]
  have ht (x : X) : (∑ y, (gram e x y)^2) = ∑ j, (e j x)^2 := by
    simp only [sq]
    change applyRow (gram e) x (gram e x) = _
    rw [gram_apply]
    change (∑ j, applyRow (gram e) x (e j) * e j x) = _
    simp only [hu]
  simp only [mass,ht]
  rw [Finset.sum_comm]
  simp [sq,h]

theorem project_euclidean (U : Submodule ℝ (EuclideanSpace ℝ X)) :
    ∃ K : X → X → ℝ, mass K = Module.finrank ℝ U ∧
      ∀ v : U, ∀ x, (v.val x) = applyRow K x v.val := by
  let b := stdOrthonormalBasis ℝ U
  let e := fun i x ↦ (b i).val x
  have h (i j) : (∑ x, e j x * e i x) = if i = j then 1 else 0 := by
    have hh := orthonormal_iff_ite.mp b.orthonormal i j
    rw [Submodule.coe_inner,EuclideanSpace.inner_eq_star_dotProduct] at hh
    simpa only [dotProduct,star_trivial] using! hh
  refine ⟨gram e,by rw [gram_mass e h,Fintype.card_fin],?_⟩
  intro v x
  rw [gram_apply]
  let L := (EuclideanSpace.projₗ (𝕜 := ℝ) x).comp U.subtype
  change L v = _
  conv_lhs => rw [← b.sum_repr' v,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,Submodule.coe_inner,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,star_trivial]
  rfl

theorem project_span (V : Submodule ℝ (X → ℝ)) :
    ∃ K : X → X → ℝ, mass K = Module.finrank ℝ V ∧
      ∀ v ∈ V, ∀ x, v x = applyRow K x v := by
  let L := (WithLp.linearEquiv 2 ℝ (X → ℝ)).symm
  obtain ⟨K,hK,h⟩ := project_euclidean (V.map L.toLinearMap)
  rw [LinearEquiv.finrank_map_eq] at hK
  exact ⟨K,hK,fun v hv ↦ h ⟨L v, v,hv,rfl⟩⟩

theorem matrix_kernel (A : Matrix I X ℝ) :
    ∃ K : X → X → ℝ, mass K = A.rank ∧ ∀ i x, A i x = applyRow K x (A i) := by
  rw [Matrix.rank_eq_finrank_span_row]
  obtain ⟨K,hK,h⟩ := project_span (Submodule.span ℝ (Set.range A.row))
  exact ⟨K,hK,fun i ↦ h (A i) (Submodule.subset_span ⟨i,rfl⟩)⟩

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

local notation "cardS" => (Fintype.card (Bits (dimension k)) : ℝ)
local notation "cardI" => (Fintype.card (HelperEntropy.Image k) : ℝ)
local notation "Kernel" => Bits (dimension k) → Bits (dimension k) → ℝ

/-- Rows range over ordinary batches and columns over messages. -/
noncomputable def responseRank (d : offer) := (Matrix.of (response k d)).rank

/-- The centered matrix already averages over the encryption coins. -/
noncomputable def centerRank (d : offer) :=
  if hk : atRoot k ≤ k then (Matrix.of (center k hk d)).rank else 0

theorem rank_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, responseRank i (d i) ≤ NativeHints.budget i) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply linear_secure hl P d hd
  filter_upwards [h] with i hi
  obtain ⟨K,hm,hK⟩ := matrix_kernel (Matrix.of (response i (d i)))
  exact ⟨K,hm.le.trans (Nat.cast_le.mpr hi),hK⟩

theorem centerRank_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, centerRank i (d i) ≤ NativeHints.budget i) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (diagonal_error hl P d hd)
    loss_small)
  filter_upwards [smaller,space,h] with i hi hs ht
  rw [centerRank,dite_eq_left hi] at ht
  obtain ⟨K,hm,hK⟩ := matrix_kernel (Matrix.of (center i hi (d i)))
  have hr := remainder_bound i hi hs (d i) K (hm.le.trans (Nat.cast_le.mpr ht))
  have he : remainder i (d i) K = 0 := by
    simp only [remainder,dite_eq_left hi]
    change |𝔼 s, ((Matrix.of (center i hi (d i))) s s -
      applyRow K s ((Matrix.of (center i hi (d i))) s))| = 0
    simp only [← hK, sub_self, Finset.expect_const Finset.univ_nonempty, abs_zero]
  rw [he,sub_zero] at hr
  apply ENNReal.ofReal_le_ofReal
  linarith only [le_abs_self (advantage (native i) (dimension i) (publicSamples i)
    (fresh i) (d i) - diagonal i (d i)), (le_abs_self _).trans hr]

end FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
