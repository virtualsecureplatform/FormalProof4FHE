import FormalProof4FHE.LWE.GSWOneCircularSharedColumnComparison

/-! # Doubling a translated column and controlling the remaining noise -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HalfMixer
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

/-! ## Using a translated column before restoring the original offsets -/

section

/-! ## Applying a public translation before reusing a column -/

section

variable {k d : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits d
local notation "Col" => Fin (Nat.choose d 2)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool
local notation "T" => batch (modulus k) d (Nat.choose d 2) (width k)
local notation "price" => FirstMask.price d (Nat.choose d 2) (width k)

def shift (P : Tr) (F : Test) : Test := fun X ↦ F (X + P)

def applyAt (c : Col) (P : Tr) (S t : ℕ) (F : Test) : Test :=
  shift P (SharedColumn.reader c 2 S t (shift (-P) F))

theorem compatible : SharedColumn.Compatible (2:R) := CleanSample.unit

theorem restore (s : Ks) (e : Ys) (P : Tr) (F : Test) :
    score (fixed s e) (shift P F) = score (fixed s (e+phase s P)) F := by
  simp only [shift,fixed,score,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv (Equiv.addRight P.1) _ _ fun A ↦ ?_
  rw [TriangleShuffle.translate]
  rfl

theorem uniform (c : Col) (P : Tr) (S t : ℕ) (F : Test) :
    score ($ᵗ Tr) (applyAt c P S t F) = score ($ᵗ Tr) F := by
  unfold applyAt shift
  rw [TableParity.translated,SharedColumn.fair c compatible,TableParity.translated]

theorem size_bound (c : Col) (P : Tr) (S t : ℕ) {a : ℕ} {F : Test} (h : Mixture T F a) :
    Mixture T (applyAt c P S t F) (price + (2*price + (price+a))) := by
  exact NativeCoupled.compose _ (bundle (HintBatches.translate input P))
    (SharedColumn.read_size c 2 S t
      (NativeCoupled.compose _ (bundle (HintBatches.translate input (-P))) h))

theorem evaluate (c : Col) (P : Tr) (S t : ℕ) (s : Ks) (e : Ys) (F : Test) :
    score (fixed s e) (applyAt c P S t F) =
      yes (SharedColumn.experiment c 2 S t s (e + phase s P) (shift (-P) F)) := by
  rw [applyAt,restore,SharedColumn.evaluate c compatible]

end

end

/-! ## The translated column at a matching phase -/

section

/-! ## Keeping the true offsets with a bounded error increment -/

section

variable {k d : ℕ}
local notation "q" => modulus k
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits d
local notation "Col" => Fin (Nat.choose d 2)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool
local notation "mag" => LatticeCrypto.centeredRepr

theorem match_phase (c : Col) (s : Ks) (P : Tr) (e u m z : Ys)
    (hu : u c + phase s P c = 0) :
    row c ((2:R) • m) ((2:R) • z) (e+u+phase s P) + phase s (-P) =
      e + (2:R) • offset m z (e c) + u := by
  have hn : phase s (-P) = -phase s P := by
    simp only [ProjectedTags.phase,Prod.fst_neg,Prod.snd_neg,vecMul_neg]; abel
  have hc : (e+u+phase s P) c = e c := by simp [add_assoc,hu]
  rw [hn,SharedColumn.row,hc]
  funext j
  simp only [Pi.add_apply,Pi.neg_apply,offset,Pi.smul_apply,smul_eq_mul]
  ring

theorem noise_bound (B S : ℕ) (e m z : Ys) (c : Col)
    (he : ∀ j, (mag (e j)).natAbs ≤ B)
    (hm : ∀ j, (mag (m j)).natAbs ≤ S) (hz : ∀ j, (mag (z j)).natAbs ≤ S) (j : Col) :
    (mag ((e + (2:R) • offset m z (e c)) j)).natAbs ≤ B + 2*(S*B+S) := by
  have h2 : (mag (2:R)).natAbs ≤ 2 := by
    simpa using centeredRepr_natCast_natAbs_le («q» := q) 2
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add (he j)
    ((centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul h2
      ((centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add
        ((centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul (hm j) (he c))) (hz j))))))

theorem keep (c : Col) (P : Tr) (S t B : ℕ) (s : Ks) (e u : Ys)
    (he : ∀ j, (mag (e j)).natAbs ≤ B)
    (hu : u c + phase s P c = 0) (F : Test) (p ε : ℝ)
    (h : ∀ f : Ys, (∀ j, (mag (f j)).natAbs ≤ B+2*(S*B+S)) →
      |score (fixed s (f+u)) F - p| ≤ ε) :
    |score (fixed s (e+u)) (applyAt c P S t F) - p| ≤ ε := by
  have hw (m : Ys) (hm : m ∈ support (coins k d S t)) (j : Col) : (mag (m j)).natAbs ≤ S :=
    UniformInterval.sample_support_centered_bound _ _ _ _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ m hm j)
  rw [evaluate,yes,SharedColumn.experiment,PartialSearch.event]
  conv_lhs => rhs; rw [← expectation_const (coins k d S t) p]
  refine iid_average _ _ _ fun m hm ↦ ?_
  rw [PartialSearch.event]
  conv_lhs => rhs; rw [← expectation_const (coins k d S t) p]
  refine iid_average _ _ _ fun z hz ↦ ?_
  rw [← Extrapolate.score,restore,match_phase c s P e u m z hu]
  exact h _ (noise_bound B S e m z c he (hw m hm) (hw z hz))

end

end

end FormalProof4FHE.LWE.GSWOneCircular.HalfMixer
