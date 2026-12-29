import FormalProof4FHE.LWE.GSWOneCircularSampleMixAlgebra

/-! # One more noisy response beside an unchanged quadratic table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SampleMix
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
open FirstMask (draw)
open TriangleCenter (yes)
open NativeBias (iid_average uniform_average)

/-! ## One genuine noisy sample with a public phase -/

section

abbrev Column (k d : ℕ) := BatchTranscript (ZMod (modulus k)) d 1
abbrev Input (k d : ℕ) :=
  BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) × Column k d

section

variable {k d : ℕ}
local notation "R" => ZMod (modulus k)
local notation "n" => Nat.choose d 2
local notation "Ks" => Bits d
local notation "V" => Fin d → ZMod (modulus k)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool
local notation "Joint" => Input k d → ProbComp Bool
local notation "Tag" => Bits d → Fin (Nat.choose d 2) → ZMod (modulus k)

def column (a : V) (y : R) : Column k d :=
  (Matrix.of fun i _ ↦ a i, fun _ ↦ y)

/-- One extra independent mask and one extra error under the same secret.
Only the response of this last sample receives the public offset u. -/
def view (χ : ProbComp R) (Z : Tag) (u : R) : ProbComp (Input k d) := do
  let s ← $ᵗ Ks
  let e ← ProbComp.sampleIID n χ
  let f ← χ
  let a ← $ᵗ V
  let X ← fixed s (e + Z s)
  pure (X, column a (binaryEmbed s ⬝ᵥ a + (f + u)))

def mix (m z : Ys) (X : Input k d) : Tr :=
  X.1 + addition m z (fun i ↦ X.2.1 i 0) (X.2.2 0)

def reader (S t : ℕ) (F : Test) : Joint := fun X ↦ do
  let m ← coins k d S t
  let z ← coins k d S t
  F (mix m z X)

variable (S t : ℕ)

theorem fixed_score (s : Ks) (e : Ys) (a : V) (f : R) (F : Test) :
    score (fixed s e) (fun X ↦ reader S t F (X,column a (binaryEmbed s ⬝ᵥ a + f))) =
      yes (experiment S t s e f F) := by
  unfold score reader
  rw [probOutput_bind_bind_swap]
  rw [PartialSearch.event]
  unfold experiment yes
  rw [PartialSearch.event]
  refine congrArg (expectation _) (funext fun m ↦ ?_)
  rw [probOutput_bind_bind_swap]
  rw [PartialSearch.event,PartialSearch.event]
  exact congrArg (expectation _) (funext fun z ↦ translate s e m z a f F)

theorem evaluate (χ : ProbComp R) (Z : Tag) (u : R) (F : Test) :
    score (view χ Z u) (reader S t F) =
      𝔼 s, expectation (ProbComp.sampleIID n χ) fun e ↦
        expectation χ fun f ↦ yes (experiment S t s (e + Z s) (f + u) F) := by
  simp only [view,score,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_congr rfl fun s _ ↦ congrArg (expectation _) (funext fun e ↦
    congrArg (expectation _) (funext fun f ↦ ?_))
  refine (Finset.expect_congr rfl (fun a _ ↦ ?_)).trans (Finset.expect_const Finset.univ_nonempty _)
  simpa only [score,PartialSearch.event] using fixed_score S t s (e+Z s) a (f+u) F

end

end

/-! ## The shifted branch through one ordinary short table -/

section

variable {k d : ℕ}
local notation "R" => ZMod (modulus k)
local notation "n" => Nat.choose d 2
local notation "Ks" => Bits d
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Tag" => Bits d → Fin (Nat.choose d 2) → ZMod (modulus k)

variable (S t : ℕ) (χ : ProbComp (ZMod (modulus k)))

def post (u : R) (F : Test) : Test := fun X ↦ do
  let f ← χ
  let m ← coins k d S t
  let z ← coins k d S t
  F (X + (0,offset m z (f + u)))

theorem body (s : Ks) (e v : Ys) (F : Test) :
    score (fixed s e) (fun X ↦ F (X + (0,v))) = score (fixed s (e+v)) F := by
  unfold score fixed
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind,
    draw,Prod.mk_add_mk,add_zero,add_assoc]

theorem post_fixed (s : Ks) (e : Ys) (u : R) (F : Test) :
    score (fixed s e) (post S t χ u F) =
      expectation χ fun f ↦ yes (experiment S t s e (f+u) F) := by
  unfold post score experiment yes
  rw [probOutput_bind_bind_swap,PartialSearch.event]
  refine congrArg (expectation _) (funext fun f ↦ ?_)
  rw [probOutput_bind_bind_swap,PartialSearch.event,PartialSearch.event]
  refine congrArg (expectation _) (funext fun m ↦ ?_)
  rw [probOutput_bind_bind_swap,PartialSearch.event,PartialSearch.event]
  exact congrArg (expectation _) (funext fun z ↦ body s e _ F)

theorem post_uniform (u : R) (F : Test) :
    score ($ᵗ Tr) (post S t χ u F) = score ($ᵗ Tr) F := by
  unfold post score
  rw [probOutput_bind_bind_swap,PartialSearch.event]
  refine (congrArg (expectation χ) (funext fun f ↦ ?_)).trans (expectation_const _ _)
  rw [probOutput_bind_bind_swap,PartialSearch.event]
  refine (congrArg (expectation _) (funext fun m ↦ ?_)).trans (expectation_const _ _)
  rw [probOutput_bind_bind_swap,PartialSearch.event]
  refine (congrArg (expectation _) (funext fun z ↦ ?_)).trans (expectation_const _ _)
  exact TableParity.translated F (0,offset m z (f+u))

theorem simulate (Z : Tag) (u : R) (F : Test) :
    score (view χ Z u) (reader S t F) = score (PackedTriangle.source χ Z) (post S t χ u F) := by
  rw [evaluate]
  simp_rw [← post_fixed]
  simp only [score,fixed,PackedTriangle.source,map_eq_bind_pure_comp,Function.comp_apply,bind_assoc,
    LawfulMonad.pure_bind,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_congr rfl fun s _ ↦ congrArg (expectation _) (funext fun e ↦ ?_)
  exact (Fintype.expect_equiv Recycle.rows _ _ fun _ ↦ rfl).symm

theorem actual (b B : ℕ) (hχ : ∀ x ∈ support χ, (mag x).natAbs ≤ B) (F : Test)
    (c ε : ℝ) (h : ∀ (s : Ks) (e : Ys), (∀ i, (mag (e i)).natAbs ≤ B + S*B + S) →
      |score (fixed s (e + Triangle.signal b s)) F - c| ≤ ε) :
    |score (view χ (Triangle.signal b) 0) (reader S t F) - c| ≤ ε := by
  have hw (m : Ys) (hm : m ∈ support (coins k d S t)) (j : Fin n) : (mag (m j)).natAbs ≤ S :=
    UniformInterval.sample_support_centered_bound _ _ _ _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ m hm j)
  rw [evaluate]
  conv_lhs => rhs; rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty c]
  refine uniform_average _ _ fun s ↦ ?_
  conv_lhs => rhs; rw [← expectation_const (ProbComp.sampleIID n χ) c]
  refine iid_average _ _ _ fun e he ↦ ?_
  conv_lhs => rhs; rw [← expectation_const χ c]
  refine iid_average _ _ _ fun f hf ↦ ?_
  rw [add_zero,yes,experiment,PartialSearch.event]
  conv_lhs => rhs; rw [← expectation_const (coins k d S t) c]
  refine iid_average _ _ _ fun m hm ↦ ?_
  rw [PartialSearch.event]
  conv_lhs => rhs; rw [← expectation_const (coins k d S t) c]
  refine iid_average _ _ _ fun z hz ↦ ?_
  rw [add_right_comm e]
  exact h s _ (distance e m z f B S
    (fun i ↦ hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he i))
    (hχ f hf) (hw m hm) (hw z hz))

theorem compare (b B : ℕ) (hχ : ∀ x ∈ support χ, (mag x).natAbs ≤ B) (F : Test) :
    |score (view χ (Triangle.signal b) (2^b)) (reader S t F) -
      score (PackedTriangle.source χ (0 : Tag)) (post S t χ (2^b) F)| ≤
      Reduction.loss n S t 1 + Reduction.loss n S t B := by
  rw [← simulate,evaluate,evaluate]
  refine uniform_average _ _ fun s ↦ iid_average _ _ _ fun e _ ↦ iid_average _ _ _ fun f hf ↦ ?_
  rw [Pi.zero_apply,add_zero]
  exact erased S t b s e f B (hχ _ hf) F

end

end FormalProof4FHE.LWE.GSWOneCircular.SampleMix
