import FormalProof4FHE.LWE.GSWOneCircularSharedColumnPermutation

/-! # Ordinary comparison after one response shift on the same triangular input -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SharedColumn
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
open Tangent.Clique.Direct.Flip.Original (size)

open SampleMix (offset coins marker adjust)

/-! ## One public shift can absorb all quadratic terms after the column operation -/

section

variable {k d : ℕ}
local notation "R" => ZMod (modulus k)
local notation "n" => Nat.choose d 2
local notation "Ks" => Bits d
local notation "Col" => Fin (Nat.choose d 2)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool
local notation "mag" => LatticeCrypto.centeredRepr

theorem kill {v : R} {b : ℕ} (hv : v * 2^b = 0) (s : Ks) (c : Col) :
    v * Triangle.signal b s c = 0 := by
  unfold Triangle.signal
  split <;> simp [hv]

theorem original (c : Col) {v : R} {b : ℕ} (hv : v * 2^b = 0)
    (s : Ks) (e m z : Ys) :
    row c (v • m) (v • z) (e+Triangle.signal b s) =
      e + v • offset m z (e c) + Triangle.signal b s := by
  funext j
  have h := kill hv s c
  simp only [row,Pi.add_apply,offset,Pi.smul_apply,smul_eq_mul]
  linear_combination (m j)*h

theorem move (c : Col) {v : R} {b : ℕ} (hv : v * 2^b = 0)
    (s : Ks) (e y m z : Ys) (hy : v * y c = 2^b) :
    row c (v • (marker s + m)) (v • z) (e + Triangle.signal b s + y) =
      row c (v • m) (v • (adjust s (e c) + z)) (e + y) := by
  have hx := SampleMix.remove b s (e+y) m (v • z) (v * e c)
  have hq : v * ((e + Triangle.signal b s + y : Ys) c) = v * e c + 2^b := by
    rw [Pi.add_apply,Pi.add_apply,mul_add,mul_add,kill hv,add_zero,hy]
  have hr : v * ((e+y) c) = v * e c + 2^b := by rw [Pi.add_apply,mul_add,hy]
  funext j
  have he := congrFun hx j
  simp only [row,Pi.add_apply,offset,Pi.smul_apply,smul_eq_mul,adjust] at he ⊢
  simp only [Pi.add_apply] at hq hr
  linear_combination he + (marker s j + m j)*hq - (m j)*hr

theorem erased (c : Col) {v : R} {b : ℕ} (hv : v * 2^b = 0)
    (S t : ℕ) (s : Ks) (e y : Ys) (hy : v * y c = 2^b)
    (B : ℕ) (he : (mag (e c)).natAbs ≤ B) (F : Test) :
    |yes (experiment c v S t s (e + Triangle.signal b s + y) F) -
      yes (experiment c v S t s (e + y) F)| ≤
      Reduction.loss n S t 1 + Reduction.loss n S t B := by
  refine SampleMix.joint S t (marker s) (adjust s (e c)) 1 B (SampleMix.small s)
    (fun j ↦ (SampleMix.control s (e c) j).trans he)
    (fun m z ↦ SampleMix.fixed s (row c (v • m) (v • z) (e+Triangle.signal b s+y)) >>= F)
    (fun m z ↦ SampleMix.fixed s (row c (v • m) (v • z) (e+y)) >>= F) ?_
  intro m z
  rw [move c hv s e y m z hy]

end

/-! ## The shifted table compared with ordinary samples -/

section

variable {k d : ℕ}
local notation "R" => ZMod (modulus k)
local notation "n" => Nat.choose d 2
local notation "Col" => Fin (Nat.choose d 2)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Tag" => Bits d → Fin (Nat.choose d 2) → ZMod (modulus k)

def post (y : Ys) (F : Test) : Test := fun X ↦ F (X+(0,y))

theorem source (χ : ProbComp R) (Z : Tag) (F : Test) :
    score (PackedTriangle.source χ Z) F =
      𝔼 s, expectation (ProbComp.sampleIID n χ) fun e ↦ score (SampleMix.fixed s (e+Z s)) F := by
  simp only [score,SampleMix.fixed,PackedTriangle.source,map_eq_bind_pure_comp,Function.comp_apply,
    bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_congr rfl fun s _ ↦ congrArg (expectation _) (funext fun e ↦ ?_)
  exact (Fintype.expect_equiv Recycle.rows _ _ fun _ ↦ rfl).symm

theorem compare (c : Col) {v : R} (hu : Compatible v) {b : ℕ} (hv : v * 2^b = 0)
    (S t : ℕ) (χ : ProbComp R) (B : ℕ) (hχ : ∀ x ∈ support χ, (mag x).natAbs ≤ B)
    (y : Ys) (hy : v * y c = 2^b) (F : Test) :
    |score (Triangle.source b χ d) (post y (reader c v S t F)) -
      score (PackedTriangle.source χ (0 : Tag)) (post y (reader c v S t F))| ≤
      Reduction.loss n S t 1 + Reduction.loss n S t B := by
  change |score (PackedTriangle.source χ (Triangle.signal b)) _ - _| ≤ _
  rw [source,source]
  refine uniform_average _ _ fun s ↦ iid_average _ _ _ fun e he ↦ ?_
  unfold post
  rw [SampleMix.body,SampleMix.body,Pi.zero_apply,add_zero,evaluate c hu,evaluate c hu]
  exact erased c hv S t s e y hy B
    (hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he c)) F

theorem ordinary (c : Col) {v : R} (hu : Compatible v) {b : ℕ} (hv : v * 2^b = 0)
    (S t : ℕ) (χ : ProbComp R) (B : ℕ) (hχ : ∀ x ∈ support χ, (mag x).natAbs ≤ B)
    (y : Ys) (hy : v * y c = 2^b) (F : Test) :
    |score (Triangle.source b χ d) (post y (reader c v S t F)) - score ($ᵗ Tr) F| ≤
      (Reduction.loss n S t 1 + Reduction.loss n S t B) +
        |score (PackedTriangle.source χ (0 : Tag)) (post y (reader c v S t F)) -
          score ($ᵗ Tr) (post y (reader c v S t F))| := by
  refine (abs_sub_le _ _ _).trans (add_le_add (compare c hu hv S t χ B hχ y hy F) ?_)
  unfold post
  rw [TableParity.translated,fair c hu]

end

/-! ## The unshifted table keeps only a low-precision error and a scaled error -/

section

variable {k d : ℕ}
local notation "R" => ZMod (modulus k)
local notation "n" => Nat.choose d 2
local notation "Ks" => Bits d
local notation "Col" => Fin (Nat.choose d 2)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool
local notation "mag" => LatticeCrypto.centeredRepr

theorem actual (c : Col) {v : R} (hu : Compatible v) {b : ℕ} (hv : v * 2^b = 0)
    (S t : ℕ) (χ : ProbComp R) (B : ℕ) (hχ : ∀ x ∈ support χ, (mag x).natAbs ≤ B)
    (F : Test) (p ε : ℝ)
    (h : ∀ (s : Ks) (e z : Ys), (∀ j, (mag (e j)).natAbs ≤ B) →
      (∀ j, (mag (z j)).natAbs ≤ S*B+S) →
      |score (SampleMix.fixed s (e + v • z + Triangle.signal b s)) F - p| ≤ ε) :
    |score (Triangle.source b χ d) (reader c v S t F) - p| ≤ ε := by
  have hw (m : Ys) (hm : m ∈ support (coins k d S t)) (j : Col) : (mag (m j)).natAbs ≤ S :=
    UniformInterval.sample_support_centered_bound _ _ _ _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ m hm j)
  change |score (PackedTriangle.source χ (Triangle.signal b)) _ - p| ≤ ε
  rw [source]
  conv_lhs => rhs; rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty p]
  refine uniform_average _ _ fun s ↦ ?_
  conv_lhs => rhs; rw [← expectation_const (ProbComp.sampleIID n χ) p]
  refine iid_average _ _ _ fun e he ↦ ?_
  have hh (i : Col) := hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he i)
  rw [evaluate c hu,yes,experiment,PartialSearch.event]
  conv_lhs => rhs; rw [← expectation_const (coins k d S t) p]
  refine iid_average _ _ _ fun m hm ↦ ?_
  rw [PartialSearch.event]
  conv_lhs => rhs; rw [← expectation_const (coins k d S t) p]
  refine iid_average _ _ _ fun z hz ↦ ?_
  rw [original c hv]
  refine h s e _ hh fun j ↦ ?_
  exact (centeredRepr_add_natAbs_le _ _).trans
    (Nat.add_le_add ((centeredRepr_mul_natAbs_le _ _).trans
      (Nat.mul_le_mul (hw m hm j) (hh c))) (hw z hz j))

end

/-! ## Circuit size for the reused column and public offsets -/

section

variable {k d : ℕ}
local notation "q" => modulus k
local notation "R" => ZMod (modulus k)
local notation "w" => width k
local notation "Col" => Fin (Nat.choose d 2)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool
local notation "T" => batch (modulus k) d (Nat.choose d 2) (width k)
local notation "price" => FirstMask.price d (Nat.choose d 2) (width k)

theorem circuit (c : Col) (m z : Ys) :
    BatchSize T w (send c m z) (2 * (scaleCost w + adder w)) := by
  have hq : q = 2^w := by unfold modulus; rfl
  have hr : BatchSize T w id 0 := input
  constructor
  · intro i j
    exact (plus hq (hr.mask i j) (times hq (hr.mask i c) (m j))).budget (by
      unfold scaleCost; omega)
  intro j
  exact (plus hq (hr.body j)
    (plus hq (times hq (hr.body c) (m j)) (constant (z j)))).budget (by unfold scaleCost; omega)

theorem read_size (c : Col) (v : R) (S t : ℕ) {a : ℕ} {F : Test} (h : Mixture T F a) :
    Mixture T (reader c v S t F) (2*price+a) := by
  apply OrderRank.choose_size (coins k d S t)
  intro m
  apply OrderRank.choose_size (coins k d S t)
  intro z
  apply TableMoment.grow (NativeCoupled.compose _ (bundle (circuit c (v • m) (v • z))) h)
  unfold FirstMask.price
  exact le_of_eq (by ring)

theorem post_size (y : Ys) {a : ℕ} {F : Test} (h : Mixture T F a) :
    Mixture T (post y F) (price+a) :=
  NativeCoupled.compose _ (bundle (HintBatches.translate input (0,y))) h

end

end FormalProof4FHE.LWE.GSWOneCircular.SharedColumn
