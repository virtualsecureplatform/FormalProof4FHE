import FormalProof4FHE.LWE.GSWOneCircularColumnSumPermutation

/-! # Comparing public translations of either sign using the same reader -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ColumnSum
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open TriangleCenter (yes)
open NativeBias (iid_average uniform_average)

open SampleMix (offset coins marker adjust)

open SharedColumn (Compatible post)

/-! ## Cancellation for either sign of the total shift -/

section

variable {k d : ℕ}
local notation "q" => modulus k
local notation "R" => ZMod (modulus k)
local notation "n" => Nat.choose d 2
local notation "Ks" => Bits d
local notation "Col" => Fin (Nat.choose d 2)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "mag" => LatticeCrypto.centeredRepr

theorem total_add (x y : Ys) : total (x+y) = total x + total y := by
  simp [total,Finset.sum_add_distrib]

theorem total_bound {x : Ys} {B : ℕ} (h : ∀ j, (mag (x j)).natAbs ≤ B) :
    (mag (total x)).natAbs ≤ n * B := by
  have hs (U : Finset (Col)) : (mag (∑ j ∈ U, x j)).natAbs ≤ U.card * B := by
    induction U using Finset.induction_on with
    | empty =>
      simpa using centeredRepr_natCast_natAbs_le («q» := q) 0
    | @insert i U hi ih =>
      rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,Nat.add_comm]
      exact (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add (h i) ih)
  simpa only [total,Finset.card_univ,Fintype.card_fin] using hs Finset.univ

theorem kill {v : R} {b : ℕ} (hv : v * 2^b = 0) (s : Ks) :
    v * total (Triangle.signal b s) = 0 := by
  rw [total,Finset.mul_sum]
  exact Finset.sum_eq_zero fun j _ ↦ SharedColumn.kill hv s j

theorem original {v : R} {b : ℕ} (hv : v * 2^b = 0)
    (s : Ks) (e m z : Ys) :
    row (v • m) (v • z) (e+Triangle.signal b s) =
      e + v • offset m z (total e) + Triangle.signal b s := by
  funext j
  simp only [row,total_add,Pi.add_apply,offset,Pi.smul_apply,smul_eq_mul]
  linear_combination (m j)*(kill hv s)

def Swing (v : R) (b : ℕ) (y : Ys) :=
  v * total y = 2^b ∨ v * total y = -(2^b)

theorem move {v : R} {b : ℕ} (hv : v * 2^b = 0)
    (s : Ks) (e y m z : Ys) (r : R) (hy : r*(v * total y) = 2^b) :
    row (v • (r • marker s + m)) (v • z) (e + Triangle.signal b s + y) =
      row (v • m) (v • (r • adjust s (total e) + z)) (e + y) := by
  funext j
  have hh : Triangle.signal b s j = -(marker s j * (2:R)^b) := by
    unfold Triangle.signal marker
    split <;> simp
  simp only [row,total_add,Pi.add_apply,offset,Pi.smul_apply,smul_eq_mul,adjust,hh]
  linear_combination (marker s j)*hy + (r * marker s j + m j)*(kill hv s)

theorem signed (r : R) (hr : r = 1 ∨ r = -1) (x : Ys) (j : Col) :
    (mag ((r • x) j)).natAbs = (mag (x j)).natAbs := by
  rcases hr with rfl|rfl <;> simp [LatticeCrypto.centeredRepr_natAbs_neg]

end

/-! ## Comparing the two branches without selecting a changed position -/

section

variable {k d : ℕ}
local notation "R" => ZMod (modulus k)
local notation "n" => Nat.choose d 2
local notation "Ks" => Bits d
local notation "Col" => Fin (Nat.choose d 2)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Tag" => Bits d → Fin (Nat.choose d 2) → ZMod (modulus k)

theorem erased {v : R} {b : ℕ} (hv : v * 2^b = 0)
    (S t : ℕ) (s : Ks) (e y : Ys) (hy : Swing v b y)
    (B : ℕ) (he : ∀ j, (mag (e j)).natAbs ≤ B) (F : Test) :
    |yes (experiment v S t s (e + Triangle.signal b s + y) F) -
      yes (experiment v S t s (e + y) F)| ≤
      Reduction.loss n S t 1 + Reduction.loss n S t (n*B) := by
  obtain ⟨r,hr,ht⟩ : ∃ r : R, (r=1 ∨ r= -1) ∧ r*(v*total y) = 2^b := by
    rcases hy with hh|hh
    · exact ⟨1,Or.inl rfl,by rw [hh,one_mul]⟩
    exact ⟨-1,Or.inr rfl,by rw [hh,neg_one_mul,neg_neg]⟩
  refine SampleMix.joint S t (r • marker s) (r • adjust s (total e)) 1 (n*B)
    (fun j ↦ (signed r hr _ j).le.trans (SampleMix.small s j))
    (fun j ↦ (signed r hr _ j).le.trans
      ((SampleMix.control s (total e) j).trans (total_bound he)))
    (fun m z ↦ SampleMix.fixed s (row (v • m) (v • z) (e+Triangle.signal b s+y)) >>= F)
    (fun m z ↦ SampleMix.fixed s (row (v • m) (v • z) (e+y)) >>= F) ?_
  intro m z
  rw [move hv s e y m z r ht]

theorem compare {v : R} (hu : Compatible v) {b : ℕ} (hv : v * 2^b = 0)
    (S t : ℕ) (χ : ProbComp R) (B : ℕ) (hχ : ∀ x ∈ support χ, (mag x).natAbs ≤ B)
    (y : Ys) (hy : Swing v b y) (F : Test) :
    |score (Triangle.source b χ d) (post y (reader v S t F)) -
      score (PackedTriangle.source χ (0 : Tag)) (post y (reader v S t F))| ≤
      Reduction.loss n S t 1 + Reduction.loss n S t (n*B) := by
  change |score (PackedTriangle.source χ (Triangle.signal b)) _ - _| ≤ _
  rw [SharedColumn.source,SharedColumn.source]
  refine uniform_average _ _ fun s ↦ iid_average _ _ _ fun e he ↦ ?_
  unfold post
  rw [SampleMix.body,SampleMix.body,Pi.zero_apply,add_zero,evaluate hu,evaluate hu]
  exact erased hv S t s e y hy B
    (fun j ↦ hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he j)) F

theorem ordinary {v : R} (hu : Compatible v) {b : ℕ} (hv : v * 2^b = 0)
    (S t : ℕ) (χ : ProbComp R) (B : ℕ) (hχ : ∀ x ∈ support χ, (mag x).natAbs ≤ B)
    (y : Ys) (hy : Swing v b y) (F : Test) :
    |score (Triangle.source b χ d) (post y (reader v S t F)) - score ($ᵗ Tr) F| ≤
      (Reduction.loss n S t 1 + Reduction.loss n S t (n*B)) +
        |score (PackedTriangle.source χ (0 : Tag)) (post y (reader v S t F)) -
          score ($ᵗ Tr) (post y (reader v S t F))| := by
  refine (abs_sub_le _ _ _).trans (add_le_add (compare hu hv S t χ B hχ y hy F) ?_)
  unfold post
  rw [TableParity.translated,fair hu]

theorem actual {v : R} (hu : Compatible v) {b : ℕ} (hv : v * 2^b = 0)
    (S t : ℕ) (χ : ProbComp R) (B : ℕ) (hχ : ∀ x ∈ support χ, (mag x).natAbs ≤ B)
    (F : Test) (p ε : ℝ)
    (h : ∀ (s : Ks) (e z : Ys), (∀ j, (mag (e j)).natAbs ≤ B) →
      (∀ j, (mag (z j)).natAbs ≤ S*(n*B)+S) →
      |score (SampleMix.fixed s (e + v • z + Triangle.signal b s)) F - p| ≤ ε) :
    |score (Triangle.source b χ d) (reader v S t F) - p| ≤ ε := by
  have hw (m : Ys) (hm : m ∈ support (coins k d S t)) (j : Col) : (mag (m j)).natAbs ≤ S :=
    UniformInterval.sample_support_centered_bound _ _ _ _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ m hm j)
  change |score (PackedTriangle.source χ (Triangle.signal b)) _ - p| ≤ ε
  rw [SharedColumn.source]
  conv_lhs => rhs; rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty p]
  refine uniform_average _ _ fun s ↦ ?_
  conv_lhs => rhs; rw [← expectation_const (ProbComp.sampleIID n χ) p]
  refine iid_average _ _ _ fun e he ↦ ?_
  have hh (i : Col) := hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he i)
  rw [evaluate hu,yes,experiment,PartialSearch.event]
  conv_lhs => rhs; rw [← expectation_const (coins k d S t) p]
  refine iid_average _ _ _ fun m hm ↦ ?_
  rw [PartialSearch.event]
  conv_lhs => rhs; rw [← expectation_const (coins k d S t) p]
  refine iid_average _ _ _ fun z hz ↦ ?_
  rw [original hv]
  refine h s e _ hh fun j ↦ ?_
  exact (centeredRepr_add_natAbs_le _ _).trans
    (Nat.add_le_add ((centeredRepr_mul_natAbs_le _ _).trans
      (Nat.mul_le_mul (hw m hm j) (total_bound hh))) (hw z hz j))

end

end FormalProof4FHE.LWE.GSWOneCircular.ColumnSum
