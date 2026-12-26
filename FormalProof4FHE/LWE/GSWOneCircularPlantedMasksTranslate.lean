import FormalProof4FHE.LWE.GSWOneCircularPlantedMasksFlood

/-! # A fixed small mask translation preserves recovery -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PlantedMasks
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "V" => ZMod (modulus (atRoot k))

open LeftoverHash (binarySubsetSum)
variable (π : Split k)

local notation "T" => Mask k
local notation "Bdy" => Body k

section

local notation "L" => GSWOneCircular.weight k
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
def translated (f : Guess k) (Z : T) := Correction.shifted k f (Z,0)

theorem translate_gates (P : Polynomial ℕ) (f : Guess k)
    (hf : ∀ i, Builds (StoredParity.Circuit.wires k) {fun x ↦ f x i} (P.eval k))
    (Z : T) (i : Fin N) :
    Builds (StoredParity.Circuit.wires k) {fun x ↦ translated k f Z x i} ((queryPoly P).eval k) := by
  rw [query_eval]
  exact (Correction.translate (native k) (publicSamples k) (show modulus k = 2^width k by
    unfold modulus; rfl) (fun x ↦ f x i) (hf i) (Z,0)).budget (Nat.le_succ _)

theorem translate_recover (f : Guess k) (Z : T) (s : Bits N) (A : T) (b : Bdy) :
    recover k (translated k f Z) s (A,b) = recover k f s (A+Z,b) := by
  unfold HelperEntropy.recover translated Correction.shifted unpack
  simp only [readView_storeTranscript,Prod.mk_add_mk,add_zero]

theorem translate_score (f : Guess k) (Z : T) (hz : Bounded k Z L) :
    score (fresh k) (recover k f) ≤ score (fresh k) (recover k (translated k f Z)) + fee k := by
  let J := fun (A : T) (s : Bits N) (b : Bdy) ↦
    expectation (ProbComp.sampleIID M (fresh k)) (fun e ↦ flag (recover k f s (A,b+e) = true))
  have ha := Fintype.expect_equiv (Equiv.addRight Z)
    (fun A ↦ 𝔼 s, J (A+Z) s (binaryEmbed s ᵥ* (A+Z)))
    (fun A ↦ 𝔼 s, J A s (binaryEmbed s ᵥ* A)) (fun _ ↦ rfl)
  rw [score_eq,score_eq,← ha]
  rw [← Finset.expect_const (ι := T) Finset.univ_nonempty (fee k),← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  rw [← Finset.expect_const (ι := Bits N) Finset.univ_nonempty (fee k),← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  have ht := (abs_probOutput_toReal_sub_le_tvDist _ _).trans (body_flood k s
    (binaryEmbed s ᵥ* A) Z (fun i j ↦ (hz i j).trans (Nat.le_add_left _ _))
    (fun b ↦ pure (recover k f s (A+Z,b))))
  simp only [PartialSearch.event,Amplify.pure_flag] at ht
  simp only [J,vecMul_add,translate_recover]
  exact sub_le_iff_le_add'.mp (abs_le.mp ht).2

noncomputable def blurred (f : Guess k) :=
  expectation (blur k) fun Z ↦ plantedScore k π (translated k f Z)

theorem above (f : Guess k) :
    ∃ Z, blurred k π f ≤ plantedScore k π (translated k f Z) := by
  obtain ⟨Z,_,hz⟩ := Finset.exists_max_image Finset.univ
    (fun Z ↦ plantedScore k π (translated k f Z)) Finset.univ_nonempty
  exact ⟨Z,(Span.mono_E (blur k) (fun a ↦ hz a (Finset.mem_univ a))).trans_eq
    (expectation_const _ _)⟩

theorem below (f : Guess k) :
    ∃ Z, Bounded k Z L ∧ plantedScore k π (translated k f Z) ≤ blurred k π f := by
  let S := Finset.univ.filter (fun Z ↦ Bounded k Z L)
  have hs : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    intro i j
    simp [LatticeCrypto.centeredRepr_eq_valMinAbs]⟩⟩
  obtain ⟨Z,hz,hm⟩ := Finset.exists_min_image S
    (fun Z ↦ plantedScore k π (translated k f Z)) hs
  refine ⟨Z,(Finset.mem_filter.mp hz).2,?_⟩
  rw [← expectation_const (blur k) (plantedScore k π (translated k f Z))]
  exact Roll.Wet.supported _ fun A ha ↦
    hm A (Finset.mem_filter.mpr ⟨Finset.mem_univ _,blur_bound k A ha⟩)

abbrev FitsGuess (P : Polynomial ℕ) (f : ∀ j, Guess j) :=
  ∀ j i, Builds (StoredParity.Circuit.wires j) {fun x ↦ f j x i} (P.eval j)

theorem recovery_of_planted (hl : Hard dimension) (S : ∀ j, Split j) (P : Polynomial ℕ)
    (f : ∀ j, Guess j) (hf : FitsGuess P f)
    (h : negligible (fun j ↦ ENNReal.ofReal (plantedScore j (S j) (f j)))) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (f j))) := by
  have ha : negligible (fun j ↦ ENNReal.ofReal
      (fourScore j (S j) (fun _ ↦ Eq) (fun _ ↦ Eq) (f j))) := by
    apply SearchFiber.decay_of_square _ (fun j ↦ four_nonneg j (S j) _)
    refine negligible_of_eventuallyLE ?_ h
    filter_upwards [smaller] with j hj
    exact ENNReal.ofReal_le_ofReal (planted_score_lower j _ _ hj)
  have hb : negligible (fun j ↦ ENNReal.ofReal (compressedRecovery j (f j))) := by
    apply SearchFiber.decay_of_square _ (fun j ↦ compressed_nonneg j (f j))
    apply SearchFiber.decay_of_square _ (fun _ ↦ sq_nonneg _)
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ha
      (negligible_ofReal_add repeat_small repeat_small))
    filter_upwards [smaller] with j hj
    rw [← pow_mul]
    exact ENNReal.ofReal_le_ofReal (le_four _ _ _ _ _ hj
      (fun _ ↦ equality_small j) (fun _ ↦ equality_small j))
  refine negligible_of_le ?_ (negligible_ofReal_add hb (recovery_gap hl P f hf))
  intro j
  apply ENNReal.ofReal_le_ofReal
  exact sub_le_iff_le_add'.mp (le_abs_self _)

theorem circular_iff_blurred (hl : Hard dimension) (S : ∀ j, Split j) :
    Circular ↔ ∀ (P : Polynomial ℕ) (f : ∀ j, Guess j), FitsGuess P f →
      negligible (fun j ↦ ENNReal.ofReal (blurred j (S j) (f j))) := by
  constructor
  · intro h P f hf
    choose Z hz using fun j ↦ above j (S j) (f j)
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (hz j))
      ((circular_iff_planted hl S).mp h (queryPoly P)
        (fun j ↦ translated j (f j) (Z j)) (fun j ↦ translate_gates j P _ (hf j) _))
  intro h
  rw [circular_iff_oneWay hl]
  intro P f hf
  choose Z hz hm using fun j ↦ below j (S j) (f j)
  let g := fun j ↦ translated j (f j) (Z j)
  have hg : FitsGuess (queryPoly P) g := fun j ↦ translate_gates j P _ (hf j) _
  have ht := recovery_of_planted hl S _ g hg (negligible_of_le
    (fun j ↦ ENNReal.ofReal_le_ofReal (hm j)) (h P f hf))
  refine negligible_of_le ?_ (negligible_ofReal_add ht fee_small)
  intro j
  rw [← recovery_score j f,← recovery_score j g]
  exact ENNReal.ofReal_le_ofReal (translate_score _ _ _ (hz j))

end

/-! ## Circuit for the four tests with two prescribed row relations -/

section

open Affine.Lossy.Gates (dotCost linear)
variable (x y : PairHalf k) (f : Guess k)
def checkAll (X : HelperEntropy.Observation k) : Bool :=
  let F := fun a b ↦ HelperEntropy.recover k f (assemble k π (a,b)) X
  F x.1 x.2 && (F y.1 x.2 && (F x.1 y.2 && (F y.1 y.2 && decide (x.1 ≠ y.1 ∧ x.2 ≠ y.2))))

theorem check_flag (X : HelperEntropy.Observation k) :
    flag (checkAll k π x y f X = true) =
      full (fun u v ↦ HelperEntropy.recover k f (assemble k π (u,v)) X = true)
        Eq Eq x.1 y.1 x.2 y.2 := by
  simp only [checkAll,full,Bool.and_eq_true,decide_eq_true_eq]

noncomputable def allCost (P : Polynomial ℕ) :=
  let b := recoverCost P
  b+(b+(b+(b+0+1)+1)+1)+1

theorem check_gates (P : Polynomial ℕ)
    (hf : ∀ i, Builds (StoredParity.Circuit.wires k) {fun X ↦ f X i} (P.eval k)) :
    Builds (signals k) {checkAll k π x y f} ((allCost P).eval k) := by
  have hm := recover_gates k f hf
  simp only [allCost,Polynomial.eval_add,Polynomial.eval_zero,Polynomial.eval_one]
  let F := fun a b ↦ hm (assemble k π (a,b))
  exact combine (F x.1 x.2) (combine (F y.1 x.2) (combine (F x.1 y.2)
    (combine (F y.1 y.2) (.constant _ (decide (x.1 ≠ y.1 ∧ x.2 ≠ y.2))) and) and) and) and

def prepare (Z : T) (e : Bdy) (A : T) : HelperEntropy.Observation k :=
  let P := plant k π x y A
  (P + Z,binaryEmbed (assemble k π x) ᵥ* P + e)

noncomputable def prepareCost (P : Polynomial ℕ) :=
  let w : Polynomial ℕ := (Polynomial.X+1)^2
  let a := w*(4*w+2)
  let b := size*((0+w*(2*a))+a)
  (size+1)*rowPolynomial*w*(b+size*((b+w*(2*a))+a)+a)+P

theorem prepare_gates (P : Polynomial ℕ) (G : HelperEntropy.Observation k → Bool)
    (hf : Builds (signals k) {G} (P.eval k))
    (Z : T) (e : Bdy) :
    Builds (signals k)
      {fun X : HelperEntropy.Observation k ↦ G (prepare k π x y Z e X.1)}
      ((prepareCost P).eval k) := by
  let A := fun X : HelperEntropy.Observation k ↦ plant k π x y X.1
  let V' := fun X : HelperEntropy.Observation k ↦ prepare k π x y Z e X.1
  let b := dotCost N W 0
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have ha (i : Fin N) (j : Fin M) : Has (signals k) W (fun X ↦ A X i j) b := by
    simp only [A,plant_dot]
    exact linear hq (fun X : HelperEntropy.Observation k ↦ X.1) input.mask (coefficients k π x y i) j
  have hb : BatchSize (signals k) W V' (b + dotCost N W b + adder W) := by
    constructor
    · intro i j
      exact (plus hq (ha i j) (constant (Z i j))).budget (by omega)
    · intro j
      exact (plus hq (linear hq A ha (binaryEmbed (assemble k π x)) j)
        (constant (e j))).budget (by omega)
  have hh := (bundle hb).series (hf.subst V')
  simp only [pull,Set.image_singleton] at hh
  simp only [prepareCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_zero,Polynomial.eval_ofNat,
    size_eq,rowPolynomial_eval]
  exact hh

end

end FormalProof4FHE.LWE.GSWOneCircular.PlantedMasks
