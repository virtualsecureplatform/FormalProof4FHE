import FormalProof4FHE.LWE.GSWOneCircularExposedGroupsProducts

/-! # Comparing stable tests restricted to disjoint samples -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExposedGroups
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (amount)
open UniformCharge (eval raw)
open PairMarkers (stored)
open UniformCharge (independent)
open SparseClique (supports)

section
variable (k : ℕ) {n : ℕ}
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Obs" => HelperEntropy.Observation k
local notation "Jx" => Fin ((2*(k+1)^4))
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "Seq" => Fin n ↪ Fin (dimension k)
local notation "Perms" => Equiv.Perm (Fin (dimension k))
local notation "Cover" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Dets" => Fin (dimension k) → ViewObserver k

def Records (D : Dets) (B : Cover) :=
  ∀ i y, eval k (D i) y = if i ∈ B y then 1 else 0

noncomputable def clear (A V : Rows) : ℝ := if Disjoint A V then 1 else 0

theorem all_clear {D : Dets} {B : Cover} (hb : Records k D B)
    (s : Seq) (x : Obs) :
    clean k D s x = clear k (positions k s) (B x) := by
  have hz : Disjoint (positions k s) (B x) ↔ ∀ i, s i ∉ B x := by
    simp [positions,Finset.disjoint_left]
  unfold clean clear
  by_cases h : ∀ i, s i ∉ B x
  · rw [ite_eq_left (hz.mpr h)]
    exact Finset.prod_eq_one fun i _ ↦ by rw [hb,ite_eq_right (h i),sub_zero]
  rw [ite_eq_right (mt hz.mp h)]
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hb,ite_eq_left hi,sub_self])

def StableAt (n : ℕ) (B : Cover) (F : offer) :=
  ∀ (A : Rows), A.card = n → ∀ y x : Obs, x = y + (0,-ActiveProducts.correction k A) →
    Disjoint A (B x) ∨ Disjoint A (B y) → eval k F x = eval k F y ∧ B x = B y

noncomputable def difference (B : Cover) (F : offer) (A : Rows) :=
  expectation (raw k) (fun x ↦ eval k F x * clear k A (B x)) -
    𝔼 x, eval k F x * clear k A (B x)

theorem unchanged {B : Cover} {D : Dets} {F : offer} (hb : Records k D B)
    (hs : StableAt k n B F) (s : Seq) :
    gap k s (fun x ↦ eval k F x * clean k D s x) = difference k B F (positions k s) := by
  simp only [gap,difference,all_clear k hb]
  refine congrArg (fun a : ℝ ↦ a - 𝔼 x, eval k F x * clear k (positions k s) (B x)) ?_
  apply congrArg (expectation (raw k))
  funext y
  let x := y+(0,adjust k s)
  let A := positions k s
  change eval k F x * clear k A (B x) = eval k F y * clear k A (B y)
  by_cases h : Disjoint A (B x) ∨ Disjoint A (B y)
  · obtain ⟨he,he'⟩ := hs A (by simp [A,positions]) y x rfl h
    rw [he,he']
  push Not at h
  simp [clear,h.1,h.2]

theorem layout {b u r : ℕ} {δ : ℝ} (hu : GroupOffsets.Bound k b δ)
    (hp : 0 ≤ δ) (hm : m ≤ n) (e : Grid)
    {B : Cover} {D : Dets} {F : offer} (hb : Records k D B)
    (hd : ∀ i, Mixture wire (D i) u) (hf : Mixture wire F r)
    (hr : r + n*(u+2) ≤ b) (hs : StableAt k n B F) :
    2^n * (𝔼 x : All, |difference k B F (positions k (selected k e x))|) ≤ loss k n δ := by
  simpa only [cost,unchanged k hb hs] using finite k hu hp hm e D hd F hf hr

/-- A uniform sample of positions is independent of the stored view. Compare
the acceptance probabilities with both tests required to avoid the record. -/
theorem stable {b u r : ℕ} {δ : ℝ} (hu : GroupOffsets.Bound k b δ)
    (hp : 0 ≤ δ) (hm : m ≤ n) (hn : n ≤ K)
    {B : Cover} {D : Dets} {F : offer} (hb : Records k D B)
    (hd : ∀ i, Mixture wire (D i) u) (hf : Mixture wire F r)
    (hr : r + n*(u+2) ≤ b) (hs : StableAt k n B F) :
    2^n * (𝔼 A ∈ supports N n, |difference k B F A|) ≤ loss k n δ := by
  obtain ⟨e⟩ := GroupGraph.grid k hn
  let _ : Nonempty Jx := ⟨⟨0,by positivity⟩⟩
  have hl := Finset.expect_le (s := Finset.univ) Finset.univ_nonempty
    (fun σ : Perms ↦ fun _ ↦ layout k hu hp hm (e.trans σ.toEmbedding) hb hd hf hr hs)
  rw [← Finset.mul_expect,Finset.expect_comm] at hl
  refine le_trans (le_of_eq ?_) hl
  conv_lhs =>
    arg 2
    rw [← Finset.expect_const (ι := All) Finset.univ_nonempty
      (𝔼 A ∈ supports N n, |difference k B F A|)]
  apply congrArg (fun v : ℝ ↦ 2^n * v)
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [← UniformMarks.average (fun A ↦ |difference k B F A|) (positions k (selected k e x))
    (by simp [positions] : (positions k (selected k e x)).card = n)]
  refine Finset.expect_congr rfl fun σ _ ↦ ?_
  rw [positions,Finset.map_map]
  rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.ExposedGroups
