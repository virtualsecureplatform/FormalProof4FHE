import FormalProof4FHE.LWE.GSWOneCircularVertexMessageSecurity

/-! # Reusing a translated column with a zero diagonal coefficient -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OffColumn
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open TriangleCenter (yes)
open NativeBias (iid_average)

open SampleMix (offset fixed coins)

open ProjectedTags (phase)
open SharedColumn (row)
open HalfMixer (shift restore)
open SharedColumn (send)

/-! ## Reusing a selected column with no diagonal multiple -/

section

variable {k d : ℕ}
local notation "Ks" => Bits d
local notation "Col" => Fin (Nat.choose d 2)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool
local notation "T" => batch (modulus k) d (Nat.choose d 2) (width k)
local notation "price" => FirstMask.price d (Nat.choose d 2) (width k)

def off (c : Col) (m : Ys) : Ys := fun j ↦ if j = c then 0 else m j

theorem unit (c : Col) (m : Ys) : IsUnit (1 + off c m c) := by simp [off]

def reader (c : Col) (S t : ℕ) (F : Test) : Test := fun X ↦ do
  let m ← coins k d S t
  let z ← coins k d S t
  F (send c (off c m) z X)

def experiment (c : Col) (S t : ℕ) (s : Ks) (e : Ys) (F : Test) : ProbComp Bool := do
  let m ← coins k d S t
  let z ← coins k d S t
  SampleMix.fixed s (row c (off c m) z e) >>= F

theorem evaluate (c : Col)
    (S t : ℕ) (s : Ks) (e : Ys) (F : Test) :
    score (SampleMix.fixed s e) (reader c S t F) = yes (experiment c S t s e F) := by
  unfold score reader
  rw [probOutput_bind_bind_swap]
  rw [PartialSearch.event]
  unfold experiment yes
  rw [PartialSearch.event]
  refine congrArg (expectation _) (funext fun m ↦ ?_)
  rw [probOutput_bind_bind_swap]
  rw [PartialSearch.event,PartialSearch.event]
  exact congrArg (expectation _) (funext fun z ↦
    SharedColumn.fixed_score c (m := off c m) (unit c m) z s e F)

theorem fair (c : Col)
    (S t : ℕ) (F : Test) :
    score ($ᵗ Tr) (reader c S t F) = score ($ᵗ Tr) F := by
  unfold score reader
  rw [probOutput_bind_bind_swap,PartialSearch.event]
  refine (congrArg (expectation _) (funext fun m ↦ ?_)).trans (expectation_const _ _)
  rw [probOutput_bind_bind_swap,PartialSearch.event]
  refine (congrArg (expectation _) (funext fun z ↦ ?_)).trans (expectation_const _ _)
  exact SharedColumn.uniform c (m := off c m) (unit c m) z F

theorem read_size (c : Col) (S t : ℕ) {a : ℕ} {F : Test} (h : Mixture T F a) :
    Mixture T (reader c S t F) (2*price+a) := by
  apply OrderRank.choose_size (coins k d S t)
  intro m
  apply OrderRank.choose_size (coins k d S t)
  intro z
  apply TableMoment.grow (NativeCoupled.compose _ (bundle (SharedColumn.circuit c (off c m) z)) h)
  unfold FirstMask.price
  exact le_of_eq (by ring)

def applyAt (c : Col) (P : Tr) (S t : ℕ) (F : Test) : Test :=
  shift P (reader c S t (shift (-P) F))

theorem uniform (c : Col) (P : Tr) (S t : ℕ) (F : Test) :
    score ($ᵗ Tr) (applyAt c P S t F) = score ($ᵗ Tr) F := by
  unfold applyAt shift
  rw [TableParity.translated,fair,TableParity.translated]

theorem size_bound (c : Col) (P : Tr) (S t : ℕ) {a : ℕ} {F : Test} (h : Mixture T F a) :
    Mixture T (applyAt c P S t F) (price + (2*price + (price+a))) := by
  exact NativeCoupled.compose _ (bundle (HintBatches.translate input P))
    (read_size c S t (NativeCoupled.compose _ (bundle (HintBatches.translate input (-P))) h))

theorem translated (c : Col) (P : Tr) (S t : ℕ) (s : Ks) (e : Ys) (F : Test) :
    score (fixed s e) (applyAt c P S t F) =
      yes (experiment c S t s (e + phase s P) (shift (-P) F)) := by
  rw [applyAt,restore,evaluate]

end

/-! ## Noise control with a zero translated signal at the chosen column -/

section

variable {k d : ℕ}
local notation "q" => modulus k
local notation "Ks" => Bits d
local notation "Col" => Fin (Nat.choose d 2)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool
local notation "mag" => LatticeCrypto.centeredRepr

theorem match_phase (c : Col) (s : Ks) (P : Tr) (e u m z : Ys)
    (hu : u c + phase s P c = 0) :
    row c (off c m) z (e+u+phase s P) + phase s (-P) =
      e + offset (off c m) z (e c) + u := by
  have hn : phase s (-P) = -phase s P := by
    simp only [ProjectedTags.phase,Prod.fst_neg,Prod.snd_neg,vecMul_neg]; abel
  have hc : (e+u+phase s P) c = e c := by simp [add_assoc,hu]
  rw [hn,SharedColumn.row,hc]
  abel

theorem noise_bound (B S : ℕ) (e m z : Ys) (c : Col)
    (he : ∀ j, (mag (e j)).natAbs ≤ B)
    (hm : ∀ j, (mag (m j)).natAbs ≤ S) (hz : ∀ j, (mag (z j)).natAbs ≤ S) (j : Col) :
    (mag ((e + offset (off c m) z (e c)) j)).natAbs ≤ B + (S*B+S) := by
  have ho : (mag (off c m j)).natAbs ≤ S := by
    unfold off
    split
    · simpa using (centeredRepr_natCast_natAbs_le («q» := q) 0).trans (Nat.zero_le S)
    exact hm j
  exact (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add (he j)
    ((centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add
      ((centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul ho (he c))) (hz j))))

theorem keep (c : Col) (P : Tr) (S t B : ℕ) (s : Ks) (e u : Ys)
    (he : ∀ j, (mag (e j)).natAbs ≤ B)
    (hu : u c + phase s P c = 0) (F : Test) (p ε : ℝ)
    (h : ∀ f : Ys, (∀ j, (mag (f j)).natAbs ≤ B+(S*B+S)) →
      |score (fixed s (f+u)) F - p| ≤ ε) :
    |score (fixed s (e+u)) (applyAt c P S t F) - p| ≤ ε := by
  have hw (m : Ys) (hm : m ∈ support (coins k d S t)) (j : Col) : (mag (m j)).natAbs ≤ S :=
    UniformInterval.sample_support_centered_bound _ _ _ _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ m hm j)
  rw [translated,yes,experiment,PartialSearch.event]
  conv_lhs => rhs; rw [← expectation_const (coins k d S t) p]
  refine iid_average _ _ _ fun m hm ↦ ?_
  rw [PartialSearch.event]
  conv_lhs => rhs; rw [← expectation_const (coins k d S t) p]
  refine iid_average _ _ _ fun z hz ↦ ?_
  rw [← Extrapolate.score,restore,match_phase c s P e u m z hu]
  exact h _ (noise_bound B S e m z c he (hw m hm) (hw z hz))

end

end FormalProof4FHE.LWE.GSWOneCircular.OffColumn
