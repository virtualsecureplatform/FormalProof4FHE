import FormalProof4FHE.LWE.GSWOneCircularNativePivotSecurity

/-! # Fixing the diagonal bits before normalizing the control ciphertexts -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeDisclosure
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (blank)
open Extrapolate (score)

open NativeBias (uniform_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot)
open NativeOrientation (pivot select act normal unpacked present unpacked_act charge prepend)
open NativePivot (low write swap place change turn revise)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open NativeHints (translated)

/-! ## Making all low diagonal mask bits independent of the ordinary batch -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "loadView" => IntervalCover.Circuit.Gates.Decode.unpack (native k) (publicSamples k) (n := N)
local notation "O" => StoredParity.Circuit.View k
local notation "δ" => Reduction.loss (count k) (wideRadius k) (retries k) 1

local notation "pin" => NativeOrientation.pivot k
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
local notation "zeroBatch" => Tangent.Twin.fixed (fresh k) (count k)
local notation "Test" => HelperEntropy.Observation k → ProbComp Bool

def force (b : Ks) (Y : O) := save (place k allBits b (loadView Y))

theorem select_place (b : Ks) (X : Obs) : select k (place k allBits b X) = b := by
  funext i
  change low k ((place k allBits b X).1 i (pin i)) = b i
  simp only [NativePivot.place_word,Finset.mem_univ,and_self,ite_true,NativePivot.low_write]

theorem change_eq (w : Ks) (X : Obs) :
    change k allBits w X = place k allBits (NativeUnit.switch k (select k X) w) X := by
  refine Prod.ext ?_ rfl
  ext i c
  simp only [change,turn,revise,NativePivot.place_word,Finset.mem_univ,true_and]
  split
  next h =>
    rw [h]
    change (if w i then swap k (X.1 i (pin i)) else X.1 i (pin i)) =
      write k (X.1 i (pin i)) (low k (X.1 i (pin i)) ^^ w i)
    cases w i <;> simp [swap,NativePivot.write_low]
  · rfl

theorem average_force (X : Obs) (F : Obs → ℝ) :
    (𝔼 w, F (change k allBits w X)) = 𝔼 b, F (place k allBits b X) := by
  refine Fintype.expect_equiv ((NativeUnit.involutive k (select k X)).toPerm _) _ _ fun w ↦ ?_
  exact congrArg F (change_eq k w X)

theorem randomize (s : Ks) (F : Test) :
    |score (zeroBatch s) F - 𝔼 b, score (zeroBatch s) (F ∘ place k allBits b)| ≤ δ := by
  have he : (𝔼 w, score (zeroBatch s) (F ∘ change k allBits w)) =
      𝔼 b, score (zeroBatch s) (F ∘ place k allBits b) := by
    simp only [score,PartialSearch.event,← HelperEntropy.exchange]
    refine congrArg (expectation _) (funext fun X ↦ ?_)
    exact average_force k X (fun Y ↦ Pr[= true | F Y].toReal)
  rw [← he,abs_sub_comm]
  conv_lhs => arg 1; rhs; rw [← Finset.expect_const (ι := Ks)
    Finset.univ_nonempty (score (zeroBatch s) F)]
  refine uniform_average _ _ (fun w ↦ ?_)
  simpa only [NativePublic.run,add_zero] using NativePivot.change_bound k s 0 allBits w F

theorem uniform_force (F : Test) :
    score ($ᵗ Obs) F = 𝔼 b, score ($ᵗ Obs) (F ∘ place k allBits b) := by
  let f := fun X ↦ Pr[= true | F X].toReal
  have he (w : Ks) : (𝔼 X, f (change k allBits w X)) = 𝔼 X, f X :=
    Fintype.expect_equiv ((NativePivot.change_twice k allBits w).toPerm _) _ f fun _ ↦ rfl
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  change (𝔼 X, f X) = 𝔼 b, 𝔼 X, f (place k allBits b X)
  rw [Finset.expect_comm]
  simp only [← average_force]
  rw [Finset.expect_comm]
  simp only [he,Finset.expect_const Finset.univ_nonempty]

end

/-! ## Conditioning on the original mask bits before normalization -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "loadView" => IntervalCover.Circuit.Gates.Decode.unpack (native k) (publicSamples k) (n := N)
local notation "δ" => Reduction.loss (count k) (wideRadius k) (retries k) 1

local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
local notation "PairTest" => (StoredParity.Circuit.View k × Bits (dimension k)) → ProbComp Bool
local notation "zeroBatch" => Tangent.Twin.fixed (fresh k) (count k)

local notation "Family" => Bits (dimension k) → ViewObserver k
open Parity (combine)

def showBits (d : Family) : PairTest := fun Y ↦ d Y.2 Y.1

def post (b : Ks) (d : offer) : offer := fun Y ↦ d (unpacked k (force k b Y)).1

theorem post_size (b : Ks) (d : offer) {r : ℕ} (hd : Mixture S d r) :
    Mixture S (post k b d) (charge.eval k + r) := by
  have hu : Builds S (pull (fun X ↦ (unpacked k X).1) S) (charge.eval k) := by
    refine NativeOrientation.dynamic k (Y := id) ?_ (fun X ↦ select k (loadView X))
      (NativeOrientation.select_wire k)
    rintro _ ⟨f,hf,rfl⟩
    exact hf
  have hh := prepend (prepend hd hu) (NativePivot.place_size k allBits b)
  rw [zero_add] at hh
  exact hh

theorem forced (a b : Ks) (d : Family) :
    (showBits k d ∘ present k a) ∘ place k allBits b =
      rawTest (post k b (d (combine a b))) := by
  funext X
  simp only [post,force,liftObserver,Function.comp_apply,present,showBits,unpacked,unpack,
    readView_storeTranscript,select_place]

theorem uniform_shift (a : Ks) (d : Family) :
    score uniformView (showBits k d ∘ unpacked k) =
      score ($ᵗ Obs) (showBits k d ∘ present k a) := by
  rw [NativePublic.ideal_eq]
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  symm
  refine Fintype.expect_equiv ((NativeProtocol.invertible k (NativeBias.pattern a)).toPerm _)
    _ _ fun X ↦ ?_
  change Pr[= true | showBits k d (present k a X)].toReal =
    Pr[= true | showBits k d (unpacked k (save (act k a X)))].toReal
  rw [unpacked_act]

theorem uniform_cases (a : Ks) (d : Family) :
    score uniformView (showBits k d ∘ unpacked k) =
      𝔼 b, score uniformView (post k b (d (combine a b))) := by
  rw [uniform_shift k a,uniform_force]
  simp only [forced,NativePublic.ideal_eq]

theorem real_cases (s a : Ks) (d : Family) :
    |score (zeroBatch s) (showBits k d ∘ present k a) -
      𝔼 b, score (translated k s 0) (post k b (d (combine a b)))| ≤ δ := by
  have he := randomize k s (showBits k d ∘ present k a)
  simp only [forced] at he
  simpa only [score,NativeHints.translated,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind,add_zero,liftObserver] using! he

noncomputable def deviation (s : Ks) (d : offer) :=
  |score (translated k s 0) d - score uniformView d|

theorem compare (s a : Ks) (d : Family) :
    |score (zeroBatch s) (showBits k d ∘ present k a) -
      score uniformView (showBits k d ∘ unpacked k)| ≤
    δ + 𝔼 b, deviation k s (post k b (d (combine a b))) := by
  refine (abs_sub_le _ _ _).trans (add_le_add (real_cases k s a d) ?_)
  rw [uniform_cases k a d,← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeDisclosure
