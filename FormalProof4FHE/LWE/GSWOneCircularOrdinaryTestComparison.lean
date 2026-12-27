import FormalProof4FHE.LWE.GSWOneCircularSameResponseSecurity

/-! # The cost of one planted projection in ordinary zero tests -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrdinaryTest
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot)
open HelperEntropy (Projection Image Base Observation displacement charge)
open LeftoverHash (binarySubsetSum)
open PlantedMasks (pulse blend blend_energy)
open HelperEntropy (modulus_split expand perturb compressed padding)
open NativePublic (offset rowMask row_phase)
open Extrapolate (score)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse (support_mono)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open ProjectionFibers (opposite halves)
open HelperEntropy (force)
open SimultaneousKeys (seeds generate joint actual shift)
open OppositePlant (plant planted)
open StoredParity.Circuit.Correction.Affine.Lossy (flood)
open HelperEntropy (resample resample_first resample_square resample_le has_point)
open ZeroResponse (zeros projected conditional adjustment)
open HelperEntropy (resample_const)
open ZeroResponse (mask)
open SameResponse (negate offsetRow)

/-! ## Translation of the mask before an ordinary zero test -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Mask" => PlantedMasks.Mask k
local notation "idx" => atRoot k

local notation "fee" => HelperEntropy.charge k
local notation "aux" => NativeAux.compressedView k
local notation "Dtest" => ViewObserver k
local notation "testLaw" => NativeHints.translated k

def lift (t : Ks) (B : Mask) : Obs := (B,binaryEmbed t ᵥ* B)

theorem zero_shift (t : Ks) (B : Mask) (D : Dtest) :
    score (testLaw t (lift k t B)) D = score (testLaw t 0) D := by
  simp only [score,NativeHints.translated,Tangent.Twin.fixed,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,add_zero]
  refine Fintype.expect_equiv (Equiv.addRight B) _ _ fun A ↦ ?_
  simp only [Equiv.coe_addRight,lift,Prod.mk_add_mk,vecMul_add]
  refine congrArg (expectation _) (funext fun e ↦ ?_)
  rw [add_right_comm (binaryEmbed t ᵥ* A) e]

noncomputable def plain (t : Ks) (B : Mask) (D : Dtest) := 𝔼 C, score (zeros k t B C) D

theorem close (hk : idx ≤ k) (t : Ks) (B : Mask) (D : Dtest) :
    |score (aux hk t (lift k t B)) D - plain k t B D| ≤ fee := by
  rw [ZeroResponse.average,plain,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun C _ ↦
    ZeroResponse.refresh k hk t t (lift k t B) C rfl rfl D)

noncomputable def error (t : Ks) (B : Mask) (D : Dtest) :=
  |score (testLaw t 0) D - plain k t B D|

theorem bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (B : Bits (dimension i) → PlantedMasks.Mask i)
        (D : Bits (dimension i) → ViewObserver i),
        (∀ t, Mixture (StoredParity.Circuit.wires i) (D t) (P.eval i)) →
        (𝔼 t, error i t (B t) (D t)) ≤ ε i := by
  obtain ⟨ε,hε,hh⟩ := NativeAux.transfer hl P
  refine ⟨_,negligible_ofReal_add hε HelperEntropy.charge_small,?_⟩
  filter_upwards [hh,Mini.Remix.smaller] with i hi hk
  intro B D hD
  unfold error
  simp_rw [← fun t ↦ zero_shift i t (B t) (D t)]
  exact ZeroResponse.triangle _ _ _ _ _
    (hi hk (fun t ↦ lift i t (B t)) D hD) (fun t ↦ close i hk t (B t) (D t))

end

/-! ## The ordinary unconditioned game tolerates arbitrary mask translations -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Mask" => PlantedMasks.Mask k
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)
local notation "Pmat" => HelperEntropy.Projection k

local notation "Dtest" => ViewObserver k
local notation "testLaw" => NativeHints.translated k
local notation "zeroGame" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "flip" => negate (dimension k)
local notation "classOf" => SameResponse.tag (ZeroResponse.first k)
local notation "Bfun" => Bits (dimension k) → PlantedMasks.Mask k
local notation "Table" => Bits (dimension k) → PlantedMasks.Mask k → ℝ

noncomputable def free (B : Table) (U : Bfun) :=
  resample classOf (fun s y ↦ 𝔼 C, expectation (seeds k) fun x ↦
    B (flip y) (mask k C x + U s))

noncomputable def entered (B : Table) (U : Bfun) :=
  resample classOf (fun s y ↦ 𝔼 C, expectation (seeds k) fun x ↦
    B (flip y) (mask k (plant k s (flip y) C) x + U s))

/-- A table on the secret and the mask for the ordinary zero experiment. -/
noncomputable def test (D : Dtest) : Table :=
  fun t A ↦ score ((fun e ↦ save (A,binaryEmbed t ᵥ* A + e)) <$> Noise) D

theorem test_unit (D : Dtest) (t : Ks) (A : Mask) : |test k D t A| ≤ 1 :=
  ZeroResponse.unit k _ D

theorem test_eq (D : Dtest) (t : Ks) (B : Mask) (C : Pmat) :
    (expectation (seeds k) fun x ↦ test k D t (mask k C x + B)) = score (zeros k t B C) D := by
  simp only [test,score,ZeroResponse.zeros,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind,PartialSearch.event]

theorem entered_eq (u : Bool) (D : Dtest) :
    entered k (test k D) (fun s ↦ offsetRow k s u) = SameResponse.game k u D := by
  simp only [entered,test_eq,SameResponse.game,ZeroResponse.conditional]

theorem free_eq (D : Dtest) (U : Bfun) :
    free k (test k D) U = resample classOf (fun s y ↦ plain k (flip y) (U s) D) := by
  simp only [free,test_eq,plain]

theorem average (D : Dtest) :
    score zeroGame D = resample classOf (fun _ y ↦ score (testLaw (flip y) 0) D) := by
  rw [ZeroResponse.zero_eq,FiberPlant.second]
  exact (Fintype.expect_equiv flip _ _ fun _ ↦ rfl).symm

theorem free_bound (D : Dtest) (U : Bfun) {ε : ℝ}
    (hb : ∀ B : Bfun, (𝔼 t, error k t (B t) D) ≤ ε) :
    |score zeroGame D - free k (test k D) U| ≤ ε := by
  have hm (t : Ks) : ∃ B : Mask, ∀ B', error k t B' D ≤ error k t B D := by
    obtain ⟨B,_,he⟩ := Finset.exists_max_image Finset.univ
      (fun B ↦ error k t B D) Finset.univ_nonempty
    exact ⟨B,fun B' ↦ he B' (Finset.mem_univ _)⟩
  choose B hh using hm
  rw [average,free_eq]
  refine (FiberPlant.abs_gap _ _ _).trans
    ((resample_le (h := fun _ y ↦ error k (flip y) (B (flip y)) D)
      (fun s y _ ↦ hh (flip y) (U s))).trans ?_)
  rw [FiberPlant.second]
  exact (Fintype.expect_equiv flip _ (fun t ↦ error k t (B t) D) (by intro; rfl)).le.trans (hb B)

end

/-! ## A single forced projection in a zero-sample acceptance test -/

section

variable (k : ℕ)
local notation "Mask" => PlantedMasks.Mask k

local notation "Bfun" => Bits (dimension k) → PlantedMasks.Mask k
local notation "Table" => Bits (dimension k) → PlantedMasks.Mask k → ℝ

noncomputable def selected : Bfun := fun s ↦ offsetRow k s true

noncomputable def bias (B : Table) := entered k B (selected k) - free k B (selected k)

theorem real_bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ D : ViewObserver i, Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        |score (GSWOneCircular.real (native i) (dimension i) (publicSamples i) (fresh i)) D -
          entered i (test i D) (selected i)| ≤ ε i := by
  obtain ⟨ε,hε,hh⟩ := SimultaneousKeys.transfer hl P
  refine ⟨_,negligible_ofReal_add hε ZeroResponse.paid_small,?_⟩
  filter_upwards [hh,Mini.Remix.smaller,OppositePlant.room,SameResponse.fits] with i hi hk hr hc
  intro D hD
  unfold selected
  rw [ZeroResponse.source_eq,entered_eq]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (SameResponse.source i hk hr hc D))
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans
    (hi hk (SameResponse.choose (ZeroResponse.first i)) (fun _ ↦ D) (fun _ ↦ hD))

theorem reduction (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ D : ViewObserver i, Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        |advantage (native i) (dimension i) (publicSamples i) (fresh i) D -
          (|bias i (test i D)|)| ≤ ε i := by
  obtain ⟨ε,hε,hh⟩ := real_bound hl P
  obtain ⟨δ,hδ,hu⟩ := bound hl P
  refine ⟨_,negligible_ofReal_add hε hδ,?_⟩
  filter_upwards [hh,hu] with i hi ht
  intro D hD
  change |(|score (GSWOneCircular.real (native i) (dimension i) (publicSamples i) (fresh i)) D -
    score (GSWOneCircular.zero (native i) (dimension i) (publicSamples i) (fresh i)) D|) -
    (|bias i (test i D)|)| ≤ ε i + δ i
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [bias,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (hi D hD)
    (free_bound i D _ (fun B ↦ ht B (fun _ ↦ D) (fun _ ↦ hD))))

theorem of_bound (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (he : negligible (fun i ↦ ENNReal.ofReal |bias i (test i (D i))|)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,hε,hh⟩ := reduction hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hε he)
  filter_upwards [hh] with i hi
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (abs_le.mp (hi (D i) (hD i))).2)

end

end FormalProof4FHE.LWE.GSWOneCircular.OrdinaryTest
