import FormalProof4FHE.LWE.GSWOneCircularHiddenSwapIdeal

/-! # Security under one uniformly random hidden bit exchange -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HiddenSwap
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativePublic (run)
open NativeParity (accept)
open EntrySwap (applyMap apply_save)
open FormalProof4FHE.BlockBinary

/-! ## A single random swap and the full pseudorandomness gap -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "pub" => publicSamples k

local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

local notation "Ix" => Index (dimension k) (count k) (width k)
local notation "Group" => Equiv.Perm (Index (dimension k) (count k) (width k))

theorem baseline {l : ℕ} (h : 0+1 ≤ cutoff k) (hl : WordSwap.pairs k 0 0 ≤ l)
    (P : Fin l × Bool ↪ Fin N) (D : offer) :
    |(𝔼 σ : Group, score realView (applyMap k (wire k σ) D)) - score idealView D| ≤
      WordSwap.error k := by
  have hp : ∀ j A B, WordSwap.Shares j P A B →
      accept (sym k D) A = accept (sym k D) B := by
    intro j A B ht
    obtain ⟨σ,rfl⟩ := shared k j P A B ht
    exact sym_invariant k D σ B
  have ht := statistical k h hl (fun _ ↦ P) mark (fun _ ↦ sym k D) (fun _ ↦ hp)
  rw [← real_sym,← ideal_sym]
  refine le_trans ?_ ht
  simpa only [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] using
    Finset.abs_expect_le Finset.univ
      (fun s ↦ run (fresh k) s (mark s) (sym k D) - score ($ᵗ Obs) (sym k D))

noncomputable def response (D : offer) (σ : Group) : ℝ :=
  score realView (applyMap k (wire k σ) D)

noncomputable def gap (D : offer) : ℝ :=
  |score realView D - score idealView D|

/-- The pair is sampled with replacement, independently of the batch and hidden from D. -/
noncomputable def swapGap (D : offer) : ℝ :=
  |score realView D - 𝔼 p : (Ix) × (Ix), response k D (Equiv.swap p.1 p.2)|

theorem response_one (D : offer) : response k D 1 = score realView D := by
  rw [response,NativePublic.real_eq,NativePublic.real_eq]
  simp only [run,liftObserver,apply_save,wire_one]

theorem response_mul (D : offer) (σ τ : Group) :
    response k (applyMap k (wire k σ) D) τ = response k D (τ * σ) := by
  rw [response,response,NativePublic.real_eq,NativePublic.real_eq]
  simp only [run,liftObserver,apply_save,wire_mul]

theorem swap_eq (D : offer) (σ : Group) :
    swapGap k (applyMap k (wire k σ) D) = |gradient (response k D) σ| := by
  simp only [swapGap,response_mul,gradient]
  rfl

def length := Fintype.card (Ix)

theorem length_eq : length k = (N + 1) * (M * W) := by
  simp [length,Index,Fintype.card_option,Fintype.card_prod]

theorem finite {l : ℕ} (h : 0+1 ≤ cutoff k) (hl : WordSwap.pairs k 0 0 ≤ l)
    (P : Fin l × Bool ↪ Fin N) (D : offer) :
    ∃ σ : Group, gap k D ≤
      (length k:ℝ)^3 * swapGap k (applyMap k (wire k σ) D) + WordSwap.error k := by
  let F := response k D
  obtain ⟨σ,_,hσ⟩ := Finset.exists_max_image Finset.univ
    (fun τ ↦ |gradient F τ|) Finset.univ_nonempty
  refine ⟨σ,?_⟩
  rw [gap,swap_eq,← response_one]
  refine (abs_sub_le _ (𝔼 τ, F τ) _).trans (add_le_add ?_ (baseline k h hl P D))
  have ht : ∀ τ, |F 1 - F τ| ≤ (length k:ℝ)^3 * |gradient F σ| := by
    intro τ
    refine (path_bound F (fun x ↦ hσ x (Finset.mem_univ _)) τ).trans ?_
    have hn : (τ.support.card:ℝ) ≤ length k := by exact_mod_cast Finset.card_le_univ _
    rw [show (length k:ℝ)^3 = (length k:ℝ) * (length k:ℝ)^2 by ring,mul_assoc]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  have hx := (Finset.abs_expect_le Finset.univ (fun τ ↦ F 1 - F τ)).trans
    (Finset.expect_le Finset.univ_nonempty (fun τ _ ↦ ht τ))
  simpa only [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] using hx

theorem converse (D : offer) : ∃ σ : Group, swapGap k D ≤
    gap k D + gap k (applyMap k (wire k σ) D) := by
  obtain ⟨σ,_,hσ⟩ := Finset.exists_max_image Finset.univ
    (fun τ : Group ↦ gap k (applyMap k (wire k τ) D)) Finset.univ_nonempty
  refine ⟨σ,?_⟩
  rw [swapGap]
  refine (abs_sub_le _ (score idealView D) _).trans (add_le_add le_rfl ?_)
  have hn : Nonempty (Ix) := ⟨(none,row (NativePublic.first k),EntrySwap.last k)⟩
  have he (p : (Ix) × (Ix)) :
      |score idealView D - response k D (Equiv.swap p.1 p.2)| ≤
        gap k (applyMap k (wire k σ) D) := by
    refine le_trans ?_ (hσ (Equiv.swap p.1 p.2) (Finset.mem_univ _))
    rw [gap,ideal_wire,abs_sub_comm]
    exact le_rfl
  have hx := (Finset.abs_expect_le Finset.univ (fun p : (Ix) × (Ix) ↦
    score idealView D - response k D (Equiv.swap p.1 p.2))).trans
      (Finset.expect_le Finset.univ_nonempty (fun p _ ↦ he p))
  simpa only [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] using hx

end

/-! ## Hidden bit exchange at the original gate budget -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

noncomputable def factor : Polynomial ℕ :=
  ((size + 1) * (rowPolynomial * (Polynomial.X + 1)^2))^3

theorem factor_eval (k : ℕ) : factor.eval k = (length k)^3 := by
  simp only [factor,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one,size_eq,rowPolynomial_eval,length_eq]
  rfl

def At (P : Polynomial ℕ) : Prop :=
  ∀ (D : ∀ k, ViewObserver k), Small D P →
    negligible (fun k ↦ ENNReal.ofReal (swapGap k (D k)))

def Secure : Prop := ∀ P, At P

theorem same_budget (P : Polynomial ℕ) :
    (∀ (D : ∀ k, ViewObserver k), Small D P →
      negligible (fun k ↦ ENNReal.ofReal (gap k (D k)))) ↔ At P := by
  constructor
  · intro hr D hd
    choose σ hσ using fun k ↦ converse k (D k)
    have hu := hr (fun k ↦ applyMap k (wire k (σ k)) (D k))
      (fun k ↦ cost k _ _ (hd k))
    exact negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal (hσ k))
      (negligible_ofReal_add (hr D hd) hu)
  intro hs D hd
  let Enough := fun k ↦ 0+1 ≤ cutoff k ∧
    Nonempty (Fin (WordSwap.pairs k 0 0) × Bool ↪ Fin (dimension k))
  have hh : ∀ᶠ k in atTop, Enough k := by
    filter_upwards [WordSwap.enough 0,WordSwap.available 0] with k hk hp
    exact ⟨hk,hp 0 (Nat.zero_le _)⟩
  have pick (k : ℕ) : ∃ σ : Equiv.Perm (Index (dimension k) (count k) (width k)), Enough k →
      gap k (D k) ≤ (length k:ℝ)^3 * swapGap k (applyMap k (wire k σ) (D k)) + WordSwap.error k := by
    by_cases he : Enough k
    · obtain ⟨σ,hσ⟩ := finite k he.1 le_rfl (Classical.choice he.2) (D k)
      exact ⟨σ,fun _ ↦ hσ⟩
    exact ⟨1,fun ht ↦ (he ht).elim⟩
  choose σ hσ using pick
  have hu := hs (fun k ↦ applyMap k (wire k (σ k)) (D k)) (fun k ↦ cost k _ _ (hd k))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (scaled factor hu) WordSwap.error_small)
  filter_upwards [hh] with k hk
  apply ENNReal.ofReal_le_ofReal
  simpa only [factor_eval,Nat.cast_pow] using hσ k hk

theorem pseudorandom_iff : Pseudorandom ↔ Secure :=
  forall_congr' same_budget

theorem circular_iff (hl : Hard dimension) : Circular ↔ Secure :=
  (circular_iff_oneWay hl).trans (pseudorandom_iff_oneWay.symm.trans pseudorandom_iff)

end

end FormalProof4FHE.LWE.GSWOneCircular.HiddenSwap
