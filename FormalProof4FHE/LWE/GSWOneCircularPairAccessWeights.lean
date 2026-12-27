import FormalProof4FHE.LWE.GSWOneCircularStoredAccessMasks

/-! # Endpoint and individual pair weights for a random block -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PairAccess
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open NativeHints (response body upperPart record observeBody)
open NativeFixedBody (uniform)
open NativeSketch (centered total deviation)
open NativeTag (OnMasks Local)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open LabelledBlock (gap)
open PairCertificates (Fractional tail)
open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshCertificates (same detail)
open RareShift (diff)

open FieldBlocks (Design allowance)
open FreshBlockMean (shift move)
open PairCertificates (Admits Reads)
open FieldBlocks (edges)
open PairPacking (Packing)
open SummaryPairs (reaction)

open PackedBlocks (free away chunk Determines Randomized)
open FreshBlockMean (coeff)

open StableChanges (Records fee)

open IntervalCover.Circuit.Gates.Decode (unpack)
open StableKey (Covered Extends)

open BlockChance (block touched)
open PairCertificates (marginal)

section

variable {n : ℕ}
local notation "X" => Fin n
local notation "Perm" => Equiv.Perm (Fin n)
local notation "Pair" => Fin n × Fin n
variable (H : Finset (Fin n))

noncomputable def vertex (i : X) (π : Perm) : ℝ := if i ∈ block H π then 1 else 0

theorem equal (x y : X) : (𝔼 π, vertex H x π) = 𝔼 π, vertex H y π := by
  let σ := Equiv.swap x y
  have hx : σ x = y := Equiv.swap_apply_left _ _
  apply Fintype.expect_equiv (Equiv.mulLeft σ)
  intro π
  change vertex H x π = vertex H y (σ * π)
  have hu : σ x ∈ block H (σ * π) ↔ x ∈ block H π := by
    simp only [block,Finset.mem_map,Equiv.coe_toEmbedding,Equiv.Perm.mul_apply,
      Equiv.apply_eq_iff_eq]
  simp [vertex,← hx,hu]

theorem vertex_mean (x : X) : (𝔼 π, vertex H x π) = (H.card:ℝ)/n := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt x.isLt)
  have h (π : Perm) : (∑ y, vertex H y π) = H.card := by
    simp only [vertex]
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_const,BlockChance.card,nsmul_eq_mul,mul_one]
  rw [eq_div_iff hn.ne',mul_comm]
  calc
    _ = ∑ _ : X, 𝔼 π, vertex H x π := by simp [nsmul_eq_mul]
    _ = ∑ y, 𝔼 π, vertex H y π := Finset.sum_congr rfl fun y _ ↦ equal H x y
    _ = _ := by rw [← Finset.expect_sum_comm]; simp only [h,
        Finset.expect_const Finset.univ_nonempty]

theorem pair_mean (hn : 2 ≤ n) (p : Pair) :
    BlockChance.freq H p.1 p.2 ≤ marginal n H.card := by
  rw [marginal,le_div_iff₀ (PairCertificates.positive hn),mul_comm]
  exact BlockChance.freq_le H p.1 p.2

variable (V : Finset (Fin n × Fin n)) (w : Fin n → ℝ) (b : (Fin n × Fin n) → ℝ)

def Covers := (∀ i, 0 ≤ w i) ∧ (∀ p ∈ V, 0 ≤ b p) ∧
    ∀ p ∈ V, p.1 ≠ p.2 → 1 ≤ w p.1 + w p.2 + b p

noncomputable def charge (m : ℕ) :=
  (∑ i, w i) * ((m:ℝ)/n) + (∑ p ∈ V, b p) * marginal n m

def Affordable (n m : ℕ) (V : Finset (Fin n × Fin n)) (q : ℝ) :=
  ∃ (w : Fin n → ℝ) (b : (Fin n × Fin n) → ℝ), Covers V w b ∧ charge V w b m ≤ q

theorem endpoint (hw : ∀ i, 0 ≤ w i) {π : Perm} {p : Pair} (hp : Meets (block H π) p) :
    w p.1 + w p.2 ≤ ∑ i, w i * vertex H i π := by
  have hn (i : X) (_ : i ∈ (Finset.univ : Finset X)) : 0 ≤ w i * vertex H i π :=
    mul_nonneg (hw i) (by unfold vertex; split <;> norm_num)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ {p.1,p.2}) (fun i hi _ ↦ hn i hi))
  rw [Finset.sum_pair hp.2.2]
  simp [vertex,hp.1,hp.2.1]

variable (J : Type) [Fintype J] [Nonempty J]

omit [Fintype J] [Nonempty J] in
theorem point (h : Covers V w b) (π : Perm) (j : J) :
    (if (π,j) ∈ touched H V J then (1:ℝ) else 0) ≤
      (∑ i, w i * vertex H i π) + ∑ p ∈ V, b p * BlockChance.ticket H p.1 p.2 π := by
  have hp (p : Pair) (hv : p ∈ V) : 0 ≤ b p * BlockChance.ticket H p.1 p.2 π :=
    mul_nonneg (h.2.1 p hv) (by unfold BlockChance.ticket; split <;> norm_num)
  split
  · next hu =>
      obtain ⟨p,hv,ht⟩ := hu
      refine (h.2.2 p hv ht.2.2).trans (add_le_add (endpoint H w h.1 ht) ?_)
      refine le_trans ?_ (Finset.single_le_sum hp hv)
      rw [BlockChance.ticket,ite_eq_left ht,mul_one]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (h.1 i)
    (by unfold vertex; split <;> norm_num)) (Finset.sum_nonneg hp)

theorem price (h : Covers V w b) (hn : 2 ≤ n) :
    RareShift.chance (touched H V J) ≤ charge V w b H.card := by
  unfold RareShift.chance
  rw [← Finset.univ_product_univ,Finset.expect_product]
  refine (Finset.expect_le_expect fun π _ ↦ Finset.expect_le Finset.univ_nonempty
    fun j _ ↦ point H V w b J h π j).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_sum_comm,Finset.expect_sum_comm,charge,
    Finset.sum_mul,Finset.sum_mul]
  simp only [← Finset.mul_expect,vertex_mean]
  exact add_le_add le_rfl (Finset.sum_le_sum fun p hp ↦
    mul_le_mul_of_nonneg_left (pair_mean H hn p) (h.2.1 p hp))

theorem prob {q : ℝ} (h : Affordable n H.card V q) (hn : 2 ≤ n) :
    RareShift.chance (touched H V J) ≤ q := by
  obtain ⟨a,c,ha,hc⟩ := h
  exact (price H V a c J ha hn).trans hc

end

end FormalProof4FHE.LWE.GSWOneCircular.PairAccess
