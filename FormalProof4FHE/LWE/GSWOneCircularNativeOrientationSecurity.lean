import FormalProof4FHE.LWE.GSWOneCircularNativeOrientationGates

/-! # One-circular security as joint pseudorandomness of masked orientation bits -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeOrientation
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

section

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (blank)
open IntervalCover.Circuit.Gates.Decode (unpack)
open Extrapolate (score)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "zeroView" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "Joint" => StoredParity.Circuit.View k × Bits (dimension k)
local notation "Test" => (StoredParity.Circuit.View k × Bits (dimension k)) → ProbComp Bool
open NativeBias (pattern)
open Tangent.Clique.Direct.Complement (flipRaw negateRows indicator flag publicMap applyTo)
open GSWQuadraticPreimageGSW
open Parity (flipBy)

open Tangent.Clique (guessAt)
open Tangent.Clique.Direct.Complement (mark)
local notation "zeroBatch" => Tangent.Twin.fixed (fresh k) (count k)

/-- The second component is the bit of the original mask XOR the given pattern. -/
def present (s : Ks) (X : Obs) : Joint :=
  (save (normal k X), Parity.combine s (select k X))

theorem unpacked_act (s : Ks) (X : Obs) :
    unpacked k (save (act k s X)) = present k s X := by
  simp only [unpacked,unpack,readView_storeTranscript,normal_act,select_act,present]

theorem pack_unpacked (X : Obs) : pack k (unpacked k (save X)) = save X := by
  simp only [unpacked,pack,unpack,readView_storeTranscript,restore]

theorem pack_present (s : Ks) (X : Obs) :
    pack k (present k s X) = save (act k s X) := by
  rw [← unpacked_act,pack_unpacked]

theorem complement_secret (s : Ks) : guessAt s (pattern s) = blank k := by
  rw [NativeFlip.guess_eq]
  funext i
  cases h : s i <;> simp [NativeSpan.flipAt,blank,pattern,h]

theorem zero_message (d : offer) (s : Ks) :
    mark g pub (applyTo g pub d (pattern s)) (guessAt s (pattern s)) =
      fun X ↦ d (save (act k s X)) := by
  rw [complement_secret]
  funext X
  have hz : stamp g pub (blank k) = (0 : Obs) := by
    have he : jointMessages (p := pub) g (blank k) = 0 := by
      funext j
      unfold errorCount at j
      refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;>
        simp [jointMessages,selfKeyMessages,binaryEmbed,blank] <;> rfl
    rw [stamp,he]
    apply Prod.ext
    · ext i j; simp [maskShift]
    ext j; simp [bodyShift]
  simp only [mark,liftObserver,hz,add_zero,applyTo,publicMap,readView_storeTranscript,act]

theorem cancel (d : offer) (s : Ks) :
    mark g pub (applyTo g pub (applyTo g pub d (pattern s)) (pattern s)) s =
      mark g pub d s := by
  funext X
  simp only [mark,applyTo,liftObserver,publicMap,readView_storeTranscript,
    NativeProtocol.invertible k _ _]

theorem fresh_bound (d : offer) (s : Ks) :
    |score (zeroBatch s) (mark g pub d s) -
      score (zeroBatch s) (fun X ↦ d (save (act k s X)))| ≤ NativeFlip.retryCost k := by
  let U := Tangent.Twin.fixed (UniformInterval.draw (modulus k) (wideRadius k)) M s
  have he : score U (mark g pub d s) = score U (fun X ↦ d (save (act k s X))) := by
    have hh := Tangent.Clique.Direct.Complement.law g pub (applyTo g pub d (pattern s))
      (pattern s) (wideRadius k) s
    rw [cancel,zero_message] at hh
    unfold score
    rw [probOutput_congr rfl hh]
  rw [NativeFlip.retryCost,two_mul]
  refine (abs_sub_le _ (score U (mark g pub d s)) _).trans (add_le_add
    (Tangent.Clique.Direct.Flip.score_distance (wideRadius k) (retries k) s _) ?_)
  rw [he,abs_sub_comm]
  exact Tangent.Clique.Direct.Flip.score_distance (wideRadius k) (retries k) s _

/-- Both experiments draw an ordinary fresh batch with one binary secret.
The first hands over its mask bits XOR that secret. The second hands
over the original bits. The normalized key is shared. -/
noncomputable def shiftedMean (D : Test) :=
  𝔼 s, score (zeroBatch s) (D ∘ present k s)

noncomputable def rawMean (D : Test) :=
  𝔼 s, score (zeroBatch s) (fun X ↦ D (save (normal k X),select k X))

noncomputable def maskedGap (D : Test) := |shiftedMean k D - rawMean k D|

theorem masked_relation (D : Test) :
    |score realView (D ∘ unpacked k) - shiftedMean k D| ≤ NativeFlip.retryCost k := by
  rw [Tangent.Clique.Direct.Complement.real_score,shiftedMean,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
  simpa only [Function.comp_def,unpacked_act] using fresh_bound k (D ∘ unpacked k) s

theorem raw_relation (D : Test) : score zeroView (D ∘ unpacked k) = rawMean k D := by
  rw [Tangent.Clique.Direct.Complement.zero_score]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  apply congrArg (score (zeroBatch s))
  funext X
  simp only [Function.comp_apply,liftObserver,unpacked,unpack,readView_storeTranscript]

theorem unpacked_gap (D : Test) :
    |advantage g N pub (fresh k) (D ∘ unpacked k) - maskedGap k D| ≤
      NativeFlip.retryCost k := by
  change |(|score realView (D ∘ unpacked k) - score zeroView (D ∘ unpacked k)|) - _| ≤ _
  rw [raw_relation,maskedGap]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact masked_relation k D

theorem packed_gap (d : offer) :
    |advantage g N pub (fresh k) d - maskedGap k (d ∘ pack k)| ≤ NativeFlip.retryCost k := by
  have hu : advantage g N pub (fresh k) ((d ∘ pack k) ∘ unpacked k) =
      advantage g N pub (fresh k) d := by
    change |score realView _ - score zeroView _| = |score realView _ - score zeroView _|
    rw [Tangent.Clique.Direct.Complement.real_score,Tangent.Clique.Direct.Complement.zero_score,
      Tangent.Clique.Direct.Complement.real_score,Tangent.Clique.Direct.Complement.zero_score]
    have he : liftObserver g N pub ((d ∘ pack k) ∘ unpacked k) = liftObserver g N pub d := by
      funext X
      simp only [liftObserver,Function.comp_apply,pack_unpacked]
    have hh (s : Ks) : mark g pub ((d ∘ pack k) ∘ unpacked k) s = mark g pub d s := by
      funext X
      exact congrFun he _
    simp only [he,hh]
  rw [← hu]
  exact unpacked_gap k _

abbrev PairTest := ∀ i, StoredParity.Circuit.View i × Bits (dimension i) → ProbComp Bool

def Efficient (P : Polynomial ℕ) (D : PairTest) :=
  ∀ i, Mixture (pairSignals i) (D i) (P.eval i)

def Secure (G : ∀ i, (StoredParity.Circuit.View i × Bits (dimension i) → ProbComp Bool)
    → ℝ) :=
  ∀ (P : Polynomial ℕ) (D : PairTest), Efficient P D →
    negligible (fun i ↦ ENNReal.ofReal (G i (D i)))

theorem back_size {P : Polynomial ℕ} {D : PairTest} (h : Efficient P D) :
    Small (fun i ↦ D i ∘ unpacked i) (charge + P) := by
  intro i
  rw [Polynomial.eval_add]
  exact prepend (h i) (unpacked_size i)

theorem circular_iff_masked : Circular ↔ Secure maskedGap := by
  constructor
  · intro h P D hd
    have he := h _ _ (back_size hd)
    refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_)
      (negligible_ofReal_add he NativeFlip.retry_small)
    have hc := neg_le_abs _ |>.trans (unpacked_gap i (D i))
    linarith
  · intro h P d hd
    have hg : Efficient (charge+P) (fun i ↦ d i ∘ pack i) := by
      intro i
      rw [Polynomial.eval_add]
      exact prepend (hd i) (pack_size i)
    refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_)
      (negligible_ofReal_add (h _ _ hg) NativeFlip.retry_small)
    have hc := (le_abs_self _).trans (packed_gap i (d i))
    linarith

end

/-! ## Independent orientation digits from native binary LWE -/

section


open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack)
open Extrapolate (score)
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "O" => StoredParity.Circuit.View k
local notation "loadView" => unpack (native k) (publicSamples k) (n := N)
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "zeroView" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "Joint" => StoredParity.Circuit.View k × Bits (dimension k)
local notation "Test" => (StoredParity.Circuit.View k × Bits (dimension k)) → ProbComp Bool
open GSWQuadraticPreimageGSW

def blind (a : Ks) (X : O) : Joint := ((unpacked k X).1,a)

noncomputable def randomMean (D : Test) := 𝔼 a, score zeroView (D ∘ blind k a)

noncomputable def randomGap (D : Test) := |shiftedMean k D - randomMean k D|

theorem blind_size (a : Ks) : Builds S (pull (blind k a) (pairSignals k)) (charge.eval k) := by
  have hw : Builds S (pull (fun X ↦ (unpacked k X).1) S) (charge.eval k) := by
    refine dynamic k (Y := id) ?_ (fun X ↦ select k (loadView X)) (select_wire k)
    rintro _ ⟨f,hf,rfl⟩
    exact hf
  have hc : Builds S (Set.range (fun i : Fin N ↦ fun _ ↦ a i)) 0 := by
    simpa using bank (fun i : Fin N ↦ fun _ ↦ a i) (fun i ↦ Builds.constant S (a i))
  have he := Builds.parallel hw hc
  rw [add_zero] at he
  unfold pairSignals pull
  rw [Set.image_union,Set.image_image,← Set.range_comp]
  exact he

theorem blind_ideal (D : Test) :
    (𝔼 a, score uniformView (D ∘ blind k a)) = score uniformView (D ∘ unpacked k) := by
  let F := fun X : Obs ↦ fun a : Ks ↦ Pr[= true | D (save X,a)].toReal
  have h₁ (a : Ks) : (𝔼 X : Obs, F (normal k X) a) = 𝔼 Y : EvenView k, F Y.1 a := by
    simpa using uniform_split k (fun X _ ↦ F X a)
  have h₂ : (𝔼 a, 𝔼 X : Obs, F (normal k X) a) =
      𝔼 X, F (normal k X) (select k X) := by
    rw [uniform_split]
    simp only [h₁]
    rw [Finset.expect_comm]
  simp only [Extrapolate.score,GSWOneCircular.ideal,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,LawfulMonad.pure_bind,blind,unpacked,unpack,readView_storeTranscript,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,← Fintype.expect_eq_sum_div_card]
  exact h₂

theorem replace_zero (hl : Hard dimension) {P : Polynomial ℕ} {D : PairTest}
    (h : Efficient P D) :
    negligible (fun i ↦ ENNReal.ofReal |randomMean i (D i) -
      score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i))
        (D i ∘ unpacked i)|) := by
  have hb (i : ℕ) : ∃ a, |randomMean i (D i) -
        score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i))
          (D i ∘ unpacked i)| ≤
      |score (GSWOneCircular.zero (native i) (dimension i) (publicSamples i) (fresh i))
          (D i ∘ blind i a) -
        score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i))
          (D i ∘ blind i a)| := by
    rw [randomMean,← blind_ideal,← Finset.expect_sub_distrib]
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun a ↦
      |score (GSWOneCircular.zero (native i) (dimension i) (publicSamples i) (fresh i))
          (D i ∘ blind i a) -
        score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i))
          (D i ∘ blind i a)|) Finset.univ_nonempty
    exact ⟨a,(Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ha)⟩
  choose a ha using hb
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (ha i))
    (NativeFlip.zero_to_ideal hl (charge+P) (fun i ↦ D i ∘ blind i (a i)) ?_)
  intro i
  rw [Polynomial.eval_add]
  exact prepend (h i) (blind_size i (a i))

theorem independent (hl : Hard dimension) {P : Polynomial ℕ} {D : PairTest}
    (h : Efficient P D) :
    negligible (fun i ↦ ENNReal.ofReal |rawMean i (D i) - randomMean i (D i)|) := by
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_)
    (negligible_ofReal_add (NativeFlip.zero_to_ideal hl _ _ (back_size h)) (replace_zero hl h))
  rw [← raw_relation,abs_sub_comm (randomMean i (D i))]
  exact abs_sub_le _ _ _

theorem gap_close (hl : Hard dimension) {P : Polynomial ℕ} {D : PairTest}
    (h : Efficient P D) :
    negligible (fun i ↦ ENNReal.ofReal |maskedGap i (D i) - randomGap i (D i)|) := by
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_) (independent hl h)
  rw [maskedGap,randomGap]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]

/-- In both branches sample an ordinary fresh LWE batch and normalize each
control using one low mask bit. Replace the vector of mask bits XOR the
secret by independent fair bits. The public rows remain in the batch. -/
theorem circular_iff_random (hl : Hard dimension) : Circular ↔ Secure randomGap := by
  rw [circular_iff_masked]
  constructor
  · intro h P D hd
    refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_)
      (negligible_ofReal_add (h _ _ hd) (gap_close hl hd))
    linarith [neg_le_abs (maskedGap i (D i) - randomGap i (D i))]
  · intro h P D hd
    refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_)
      (negligible_ofReal_add (h _ _ hd) (gap_close hl hd))
    linarith [le_abs_self (maskedGap i (D i) - randomGap i (D i))]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeOrientation
