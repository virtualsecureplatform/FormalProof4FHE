import FormalProof4FHE.LWE.GSWOneCircularTableMomentSecurity

/-! # A second moment for the original stored key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalMoment
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding mass
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open IntervalDepth (law real_law real_signal)

open TableMoment (second shift shift_sq gateBound)
open TableParity (Near dist)
open IntervalCover.Circuit.Gates.Decode (unpack)
open PositiveSet (moved)
open FirstParity (given guess)

/-! ## Raw and stored forms of the genuine key -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "Y" => Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "signal" => StoredParity.signal (native k) (n := dimension k) (publicSamples k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "µ" => noise k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "S" => StoredParity.Circuit.wires k
local notation "dir" A:arg => -ActiveProducts.correction k A
local notation "raw" => batch (modulus k) (dimension k) (count k) (width k)
local notation "Test" => HelperEntropy.Observation k → ProbComp Bool
local notation "source" => given (noise k) (signal)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "decode" => unpack (native k) (n := N) (publicSamples k)
local notation "via" => liftObserver (native k) (dimension k) (publicSamples k)

theorem decode_cost {a : ℕ} {F : Test} (hf : Mixture raw F a) :
    Mixture S (fun X ↦ F (decode X)) a := by
  have hu : Builds S (pull (decode) raw) 0 := .wires (Set.Subset.refl _)
  simpa only [zero_add] using NativeCoupled.compose (decode) hu hf

theorem lift_cost {a : ℕ} {D : offer} (hd : Mixture S D a) : Mixture raw (via D) a := by
  have hs : Builds raw (pull (save) S) 0 := by
    apply Builds.wires
    unfold StoredParity.Circuit.wires stored pull
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
    exact Set.image_subset_iff.mpr fun _ hf ↦ hf
  have ht := NativeCoupled.compose (save) hs hd
  rw [zero_add] at ht
  exact ht

theorem via_decode (F : Test) : via (fun X ↦ F (decode X)) = F := by
  funext X
  simp only [liftObserver,unpack,readView_storeTranscript]

theorem additive (D : offer) (s : Ks) (v : Y) :
    score (source s) (fun X ↦ via D (X+(0,v))) =
      IntervalDepth.observe k µ D s (signal s + v) := by
  have hz (X : Obs) (u : Y) : X + (0,u) = (X.1,X.2+u) := Prod.ext (add_zero _) rfl
  simp only [score,given,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind,
    PackedOrdinary.shift,IntervalDepth.observe,NativePublic.run,hz,add_assoc]

theorem original (D : offer) (s : Ks) : score (source s) (via D) = law k µ mark s D := by
  rw [real_signal]
  simpa only [Prod.mk_zero_zero,add_zero] using additive k D s 0

theorem convert (D : offer) : SecretFilter.distance k D = dist µ signal (via D) := by
  rw [SecretFilter.distance,TableParity.dist,FirstParity.marginal,real_law]
  simp only [original]
  simp only [score,GSWOneCircular.ideal,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind]
  rfl

theorem near {a : ℕ} {δ : ℝ} (h : ∀ D : offer, Mixture S D a → SecretFilter.distance k D ≤ δ) :
    Near µ signal a δ := by
  intro F hf
  have he := h _ (decode_cost k hf)
  rwa [convert,via_decode] at he

theorem residual_eq (D : offer) (A : Rows) :
    (𝔼 s, PositiveSet.residual k D s A) = shift µ signal (via D) (dir A) := by
  unfold shift
  simp only [original,additive,PositiveSet.residual,moved,sub_eq_add_neg]
  rfl

end

/-! ## Averaging the squared Walsh coefficient on one key -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "signal" => StoredParity.signal (native k) (n := dimension k) (publicSamples k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "µ" => noise k
local notation "S" => StoredParity.Circuit.wires k
local notation "dir" A:arg => -ActiveProducts.correction k A
local notation "raw" => batch (modulus k) (dimension k) (count k) (width k)
local notation "source" => given (noise k) (signal)
local notation "via" => liftObserver (native k) (dimension k) (publicSamples k)
local notation "cost" a:arg => FirstMask.gates (dimension k) (count k) (width k) a
local notation "twice" => (2*(width k:ℝ))
local notation "family" => PositiveSet.sets k
local notation "tests" D:arg A:arg => guess (dir A) (via D) 1

noncomputable def moment (D : offer) (A : Rows) :=
  second (source) (tests D A)

noncomputable def average (D : offer) := 𝔼 A ∈ family, moment k D A

theorem inhabited (hk : FreeSet.Ready k) : (family).Nonempty := by
  obtain ⟨a,_,h⟩ := PositiveSet.plenty k hk
  exact Finset.card_pos.mp (lt_of_lt_of_le (by positivity) h)

theorem square (D : offer) (A : Rows) :
    (𝔼 s, PositiveSet.residual k D s A)^2 ≤ twice^2 * moment k D A := by
  rw [residual_eq]
  exact shift_sq _ _ _ _

theorem combined (hk : FreeSet.Ready k) (D : offer) :
    (PositiveSet.mean k D)^2 ≤ twice^2 * average k D := by
  rw [PositiveSet.mean,average,Finset.mul_expect]
  exact (HelperEntropy.square_mean (inhabited k hk) _).trans
    (Finset.expect_le_expect fun A _ ↦ square k D A)

theorem cost_of_guess {D : offer} {a : ℕ} (hd : Mixture S D a) (A : Rows) (x : Ks) :
    Mixture raw ((tests D A) x) (cost a) :=
  TableParity.pin (D := tests D A) (FirstParity.guess_cost _ (lift_cost k hd) 1) x

theorem positive (D : offer) : 0 ≤ average k D := by
  refine Finset.expect_nonneg fun A _ ↦ Finset.expect_nonneg fun s _ ↦ ?_
  exact (sq_nonneg _).trans (NativeOrbit.mean_square (source s) (TableMoment.term (tests D A) s))

theorem estimate {D : offer} {a : ℕ} (hd : Mixture S D a) {δ : ℝ}
    (hn : Near µ signal (gateBound N M W a) δ) (A : Rows) :
    moment k D A ≤ TableMoment.allowance k N δ :=
  TableMoment.small _ _ hn _ (cost_of_guess k hd A)

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalMoment
