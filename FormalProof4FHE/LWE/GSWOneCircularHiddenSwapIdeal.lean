import FormalProof4FHE.LWE.GSWOneCircularHiddenSwapWire

/-! # Uniform comparison by averaging over the permutations -/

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

/-! ## Symmetrizing the observer over all input positions -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "pub" => publicSamples k
local notation "Test" => HelperEntropy.Observation k → ProbComp Bool

local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

local notation "Group" => Equiv.Perm (Index (dimension k) (count k) (width k))

noncomputable local instance permSample : SampleableType (Group) := SampleableType.ofFintype _

noncomputable def sym (D : offer) : Test :=
  fun X ↦ do
    let σ ← $ᵗ (Group)
    (rawTest D) (wire k σ X)

theorem sym_eq (D : offer) (X : Obs) :
    accept (sym k D) X = 𝔼 σ : Group, accept (rawTest D) (wire k σ X) := by
  simp only [NativeParity.accept,sym,probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]

theorem score_sym (D : offer) (μ : ProbComp Obs) (Z : Obs → Obs) :
    score μ (fun X ↦ sym k D (Z X)) =
      𝔼 σ : Group, score μ (fun X ↦ (rawTest (applyMap k (wire k σ) D)) (Z X)) := by
  simp only [score,PartialSearch.event,sym,probOutput_bind_uniform_fintype_toReal,
    ← Fintype.expect_eq_sum_div_card,liftObserver,apply_save]
  exact HelperEntropy.exchange μ (fun X σ ↦ accept (rawTest D) (wire k σ (Z X)))

theorem real_sym (D : offer) :
    (𝔼 s, run (fresh k) s (mark s) (sym k D)) =
      𝔼 σ : Group, score realView (applyMap k (wire k σ) D) := by
  simp only [NativePublic.real_eq,run,score_sym]
  rw [Finset.expect_comm]

theorem ideal_sym (D : offer) :
    score ($ᵗ Obs) (sym k D) = score idealView D := by
  have he (σ : Group) := (NativePublic.ideal_eq k (applyMap k (wire k σ) D)).symm.trans
    (ideal_wire k σ D)
  simpa only [id,he,Finset.expect_const Finset.univ_nonempty] using score_sym k D ($ᵗ Obs) id

theorem sym_invariant (D : offer) (τ : Group) (X : Obs) :
    accept (sym k D) (wire k τ X) = accept (sym k D) X := by
  rw [sym_eq,sym_eq]
  refine Fintype.expect_equiv (Equiv.mulLeft τ) _ _ ?_
  intro σ
  rw [wire_mul]
  rfl

end

/-! ## Statistical comparison with a uniform batch conditional on the secret -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Col" => Fin (count k)
local notation "Body" => Correction.Affine.Body k
local notation "Test" => HelperEntropy.Observation k → ProbComp Bool

open WordSwap (pairs Shares error)

variable {l : ℕ}
local notation "Pool" => Fin l × Bool ↪ Fin (dimension k)

theorem shares_add (j : Col) (P : Pool) (A B : Obs) (v : Body) (h : Shares j P A B) :
    Shares j P (A + (0,v)) (B + (0,v)) := by
  simpa only [Shares,Prod.fst_add,Prod.snd_add,add_zero,add_left_inj] using h

theorem translated (h : 0+1 ≤ cutoff k) (hl : pairs k 0 0 ≤ l)
    (P : Col → (Pool)) (Z : Ks → Obs) (F : Ks → Test)
    (hf : ∀ s j A B, Shares j (P j) A B → accept (F s) A = accept (F s) B)
    (v : Body) :
    (𝔼 s, |run (fresh k) s (Z s) (F s) - run (fresh k) s (0,v) (F s)|) ≤ error k := by
  have hr : NativeCube.Room (4^(0+1)*(2*(k+1)+2*0+k+1)) (0+1) (2*(k+1)) (2*0) k := by
    rw [NativeCube.Room,← mul_pow,show (2:ℕ)*2=4 by decide]
  have hb : 2^(cutoff k-1+1) ≤ GSWOneCircular.weight k := by
    rw [Nat.sub_add_cancel h]
    exact le_rfl
  let G := fun s (X : Obs) ↦ F s (X + (0,v))
  have hg (s : Ks) (j : Col) : WordSwap.Questions 0 0 j (P j) (G s) := by
    refine WordSwap.invariant _ _ _ ?_
    intro A B ht
    exact hf s j _ _ (shares_add k j (P j) A B v ht)
  have he := WordSwap.averaged (wideRadius k) (retries k) (WordSwap.split k h)
    (Nat.zero_le (cutoff k-1)) hr hb P hl (fun s ↦ Z s - (0,v)) G
    (fun s j _ ↦ WordSwap.questions_bound _ _ (hg s j))
  simpa only [run,G,add_zero,add_assoc,sub_add_cancel] using! he

theorem statistical (h : 0+1 ≤ cutoff k) (hl : pairs k 0 0 ≤ l)
    (P : Col → (Pool)) (Z : Ks → Obs) (F : Ks → Test)
    (hf : ∀ s j A B, Shares j (P j) A B → accept (F s) A = accept (F s) B) :
    (𝔼 s, |run (fresh k) s (Z s) (F s) - score ($ᵗ Obs) (F s)|) ≤ error k := by
  have he (s : Ks) : run (fresh k) s (Z s) (F s) - score ($ᵗ Obs) (F s) =
      𝔼 v : Body, (run (fresh k) s (Z s) (F s) - run (fresh k) s (0,v) (F s)) := by
    have hv := NativePublic.all_random (fresh k) s (0:Obs) (F s)
    simp only [add_zero] at hv
    rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,hv]
  simp only [he]
  refine (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun v _ ↦ translated k h hl P Z F hf v

end

end FormalProof4FHE.LWE.GSWOneCircular.HiddenSwap
